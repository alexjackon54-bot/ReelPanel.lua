-- Reel Panel | Dark/White Granite Visual Edition | Real Executor | v2.0.0
-- v2.0.0: hardened map detection (evidence source + debounced unknown state), real performance
--          profiles (Ultra Low / Low / Balanced / High / Custom), in-place visual updates,
--          cached fish metadata, centralised settings handlers, diagnostics tab, weight unit
--          conversion, label layouts, distance formats and numerous reliability fixes.
-- v1.9.2: independent lightweight fish-weight label option with safe metadata parsing.
-- Auto Reel and Fish Logs remain removed. Client-side visual features only; no automated fishing input.

local Players = game:GetService("Players")
local Workspace = game:GetService("Workspace")
local UserInputService = game:GetService("UserInputService")
local TweenService = game:GetService("TweenService")
local Lighting = game:GetService("Lighting")
local HttpService = game:GetService("HttpService")
local RunService = game:GetService("RunService")
local UI = {} -- UI/runtime namespace; also avoids exceeding Luau's 200-local chunk limit.
UI.VERSION = "2.0.0"
UI.SAVE_VERSION = 10
local VERSION = UI.VERSION
local SAVE_VERSION = UI.SAVE_VERSION
local LocalPlayer = Players.LocalPlayer

if not LocalPlayer then
    warn("[Reel Panel] LocalPlayer is unavailable. Inject after joining the game.")
    return
end

-- Clean up an older Reel Panel or legacy build before creating another copy.
if getgenv then
    local previous = getgenv().ReelPanel or getgenv().LockedFishingESP
    if previous and previous.Unload then
        pcall(previous.Unload)
    end
end

local running = true
local espEnabled = false
local tracked = {}
local trackedByAdornee = {}
local trackedCount = 0
local trackedBaits = {}
local trackedBaitsByAdornee = {}
local trackedBaitCount = 0
local knownFishCandidates = setmetatable({}, { __mode = "k" })
local knownBaitCandidates = setmetatable({}, { __mode = "k" })
local candidateIndexReady = false
local tracerCandidates = {}
local tracerLayer
local tracerGui
local tracerEnabled = false
local tracerGeneration = 0
local connections = {}
local workspaceConnections = {}
local scanGeneration = 0
local baitScanGeneration = 0
local updaterGeneration = 0
local gui
local status
local getRootPart
local updateBaitStatus
local japanThemeActive = false
local applyMapTheme

-- Low-end friendly defaults. The initial Workspace scan is performed once
-- per ESP enable/filter change, in batches. New fish are then handled by events.
local DISTANCE_UPDATE_INTERVAL = 2.25
local SCAN_BATCH_SIZE = 120
local PERFORMANCE_PROFILE = "Balanced"
local TRACER_FPS = 20
local TRACER_ORIGIN = "Bottom"
local TRACER_SMOOTHNESS = 0.72

-- Fish names read from the supplied Fishdex video and collection screenshots.
-- Names are normalized before matching, so spaces, hyphens, and capitalization
-- do not matter (for example, "Mahi-Mahi" also matches "MahiMahi").
local SPECIES_NAMES = {
    "Amberjack",
    "Arapaima",
    "Oarfish",
    "Peacock Bass",
    "Shortfin Mako",
    "Striped Marlin",
    "Goblin Shark",
    "Barracuda",
    "Black Grouper",
    "Blue Marlin",
    "Bluegill",
    "Bonito",
    "Bonnethead Shark",
    "Bull Shark",
    "Cero Mackerel",
    "Clown Knifefish",
    "Cobia",
    "Crevalle Jack",
    "Dogtooth Tuna",
    "Florida Gar",
    "Goliath Grouper",
    "Great Barracuda",
    "Grunt",
    "Hardhead Catfish",
    "Juvenile Tarpon",
    "Kingfish",
    "Ladyfish",
    "Leech",
    "Lane Snapper",
    "Largemouth Bass",
    "Lemon Shark",
    "Mahi-Mahi",
    "Mangrove Snapper",
    "Mojarra",
    "Needlefish",
    "Nurse Shark",
    "Ocean Sunfish",
    "Sailfish",
    "Sawfish",
    "Sergeant Major",
    "Sevenband Grouper",
    "Sheepshead",
    "Silver Arowana",
    "Skipjack Tuna",
    "Snakehead",
    "Snook",
    "Southern Stingray",
    "Spanish Mackerel",
    "Spotted Seatrout",
    "Tarpon",
    "Tripletail",
    "Wahoo",
    "White Marlin",
    "Yellowfin Tuna",
    "Yellowtail Jack",
}

-- Bait options shown in the supplied in-game bait guide. "From Your Bag" is a
-- bait source, not a physical bait species/model, so it is not an ESP target.
local BAIT_NAMES = {
    "Pilchard",
    "Threadfin",
    "Pinfish",
    "Finger Mullet",
    "Shiner",
}

-- Persistent configuration and map-region membership --------------------------
local function normalizeName(name)
    return string.lower(tostring(name or "")):gsub("[^%w]", "")
end


-- Active-map detection is deliberately event-driven. The script inspects
-- Workspace once at startup, caches named map roots, then only checks those
-- cached roots every few seconds (not the entire Workspace every frame).
local MAP_ATTRIBUTE_KEYS = {
    "CurrentMap", "MapName", "ActiveMap", "Region", "Zone", "Island", "Location", "WorldName",
    "CurrentRegion", "ActiveRegion", "MapKey",
}
local JAPAN_MAP_MARKERS = { "japan", "sakura", "cherryblossom", "tokyo", "kyoto", "nihon", "hokkaido", "honshu" }
local FLORIDA_MAP_MARKERS = { "florida", "keywest", "keybiscayne", "miami", "everglades" }
local MAP_NAME_SUFFIXES = { "", "map", "island", "zone", "world", "area", "region", "keys" }
local MAP_ATTRIBUTE_CARRIERS = {
    map = true, maps = true, world = true, worlds = true,
    region = true, zone = true, island = true, location = true,
    activemap = true, currentmap = true, mainmap = true,
}
local MAP_BOUNDS_PART_LIMIT = 400
local mapCandidates = {}
local mapCandidateCount = 0
local mapScanFinished = false
local mapScanGeneration = 0
local mapRefreshQueued = false

-- Matches a map theme from a string value. Object names must match a marker
-- exactly or marker + a common map suffix, which avoids false positives on
-- unrelated objects. Attribute values may also contain the marker anywhere.
local function classifyMapValue(value, fromAttribute)
    local n = normalizeName(value)
    if n == "" then return nil end
    local function matches(markers)
        for _, marker in ipairs(markers) do
            for _, suffix in ipairs(MAP_NAME_SUFFIXES) do
                if n == marker .. suffix then
                    return true
                end
            end
            if fromAttribute and #marker >= 5 and n:find(marker, 1, true) then
                return true
            end
        end
        return false
    end
    if matches(JAPAN_MAP_MARKERS) then return "Japan" end
    if matches(FLORIDA_MAP_MARKERS) then return "Florida" end
    return nil
end

local function getMapHint(instance, depth)
    depth = depth or 0
    if depth > 2 then return nil end
    if not instance or not (instance:IsA("Model") or instance:IsA("Folder") or instance:IsA("BasePart")) then
        return nil
    end

    local nameTheme = classifyMapValue(instance.Name, false)
    if nameTheme then return nameTheme end

    -- Attribute checks are limited to top-level Workspace objects and obvious
    -- map containers instead of running ten GetAttribute calls on every part.
    local normalizedObjectName = normalizeName(instance.Name)
    if instance.Parent ~= Workspace and not MAP_ATTRIBUTE_CARRIERS[normalizedObjectName] then
        return nil
    end
    for _, key in ipairs(MAP_ATTRIBUTE_KEYS) do
        local ok, value = pcall(instance.GetAttribute, instance, key)
        if ok and type(value) == "string" then
            local theme = classifyMapValue(value, true)
            if theme then return theme end
        end
        local child = instance:FindFirstChild(key)
        if child then
            if child:IsA("StringValue") then
                local theme = classifyMapValue(child.Value, true)
                if theme then return theme end
            elseif child:IsA("ObjectValue") and child.Value then
                local theme = getMapHint(child.Value, depth + 1)
                if theme then return theme end
            end
        end
    end
    return nil
end

local function getMapCandidateBounds(instance)
    if not instance or not instance.Parent then return nil end
    if instance:IsA("Model") then
        local ok, cf, size = pcall(function()
            return instance:GetBoundingBox()
        end)
        if ok then return cf.Position, size end
    elseif instance:IsA("BasePart") then
        return instance.Position, instance.Size
    elseif instance:IsA("Folder") then
        local minX, minY, minZ = math.huge, math.huge, math.huge
        local maxX, maxY, maxZ = -math.huge, -math.huge, -math.huge
        local found = false
        local visited = 0
        for _, descendant in ipairs(instance:GetDescendants()) do
            if descendant:IsA("BasePart") then
                visited += 1
                if visited > MAP_BOUNDS_PART_LIMIT then break end
                local pos = descendant.Position
                local half = descendant.Size * 0.5
                minX = math.min(minX, pos.X - half.X)
                minY = math.min(minY, pos.Y - half.Y)
                minZ = math.min(minZ, pos.Z - half.Z)
                maxX = math.max(maxX, pos.X + half.X)
                maxY = math.max(maxY, pos.Y + half.Y)
                maxZ = math.max(maxZ, pos.Z + half.Z)
                found = true
            end
        end
        if found then
            local center = Vector3.new((minX + maxX) * 0.5, (minY + maxY) * 0.5, (minZ + maxZ) * 0.5)
            local size = Vector3.new(maxX - minX, maxY - minY, maxZ - minZ)
            return center, size
        end
    end
    return nil
end

local function registerMapCandidate(instance)
    if not instance or mapCandidates[instance] then return false end
    local theme = getMapHint(instance)
    if not theme then return false end

    -- Prefer the highest named map root to avoid tracking every object beneath it.
    for existing, data in pairs(mapCandidates) do
        if data.theme == theme then
            local ok, insideExisting = pcall(instance.IsDescendantOf, instance, existing)
            if ok and insideExisting then return false end
        end
    end
    for existing, data in pairs(mapCandidates) do
        if data.theme == theme then
            local ok, existingInside = pcall(existing.IsDescendantOf, existing, instance)
            if ok and existingInside then
                mapCandidates[existing] = nil
                mapCandidateCount = math.max(0, mapCandidateCount - 1)
            end
        end
    end

    local center, size = getMapCandidateBounds(instance)
    mapCandidates[instance] = { theme = theme, center = center, size = size }
    mapCandidateCount += 1
    return true
end

local function unregisterMapCandidate(instance)
    if mapCandidates[instance] then
        mapCandidates[instance] = nil
        mapCandidateCount = math.max(0, mapCandidateCount - 1)
        return true
    end
    return false
end

local function readCurrentMapAttributes(instance)
    if not instance then return nil end
    for _, key in ipairs(MAP_ATTRIBUTE_KEYS) do
        local ok, value = pcall(instance.GetAttribute, instance, key)
        if ok and type(value) == "string" then
            local theme = classifyMapValue(value, true)
            if theme then return theme end
        end
    end
    return nil
end

local function getMapProbePosition()
    if getRootPart then
        local root = getRootPart()
        if root and root.Parent then return root.Position end
    end
    local character = LocalPlayer.Character
    if character then
        local humanoid = character:FindFirstChildOfClass("Humanoid")
        if humanoid and humanoid.SeatPart then return humanoid.SeatPart.Position end
    end
    return nil
end

-- Returns the detected theme plus the evidence that produced it:
--   "attribute" (Workspace/player attribute or value object),
--   "bounds"    (player is inside a cached map container),
--   "nearest"   (closest cached map container within 1400 studs),
--   "single"    (only one map container exists in the place).
-- Returns nil, nil when the available evidence is insufficient.
local function detectActiveMapThemeWithSource()
    local directTheme = readCurrentMapAttributes(Workspace) or readCurrentMapAttributes(LocalPlayer)
    if not directTheme and LocalPlayer.Character then
        directTheme = readCurrentMapAttributes(LocalPlayer.Character)
    end
    if directTheme then return directTheme, "attribute" end

    local probe = getMapProbePosition()
    local insideTheme = nil
    local insideVolume = math.huge
    local nearestTheme = nil
    local nearestDistance = math.huge
    local validCount = 0
    local onlyTheme = nil

    for instance, data in pairs(mapCandidates) do
        if not instance.Parent then
            unregisterMapCandidate(instance)
        else
            validCount += 1
            onlyTheme = data.theme
            if (not data.center or not data.size) then
                local center, size = getMapCandidateBounds(instance)
                data.center, data.size = center, size
            end
            if probe and data.center and data.size then
                local delta = probe - data.center
                local half = data.size * 0.5
                local inside = math.abs(delta.X) <= half.X + 180
                    and math.abs(delta.Y) <= half.Y + 260
                    and math.abs(delta.Z) <= half.Z + 180
                local distance = delta.Magnitude
                if inside then
                    local volume = math.max(1, data.size.X * data.size.Y * data.size.Z)
                    if volume < insideVolume then
                        insideVolume = volume
                        insideTheme = data.theme
                    end
                elseif distance < nearestDistance then
                    nearestDistance = distance
                    nearestTheme = data.theme
                end
            end
        end
    end

    if insideTheme then return insideTheme, "bounds" end
    if nearestTheme and nearestDistance <= 1400 then return nearestTheme, "nearest" end
    if validCount == 1 then return onlyTheme, "single" end
    return nil, nil
end

local function detectActiveMapTheme()
    local theme = detectActiveMapThemeWithSource()
    return theme
end

local function queueMapThemeRefresh()
    if mapRefreshQueued then return end
    mapRefreshQueued = true
    task.delay(0.35, function()
        mapRefreshQueued = false
        if running and applyMapTheme then
            local detected, source = detectActiveMapThemeWithSource()
            applyMapTheme(detected, source)
        end
    end)
end

local DATA_FOLDER = "ReelPanel"
local DATA_PATH = DATA_FOLDER .. "/ReelPanelData.json"
local LEGACY_DATA_PATH = "GooginFisher/GooginFisherData.json"
local FILE_STORAGE_AVAILABLE = type(readfile) == "function" and type(writefile) == "function"
local loadedLegacyData = false
local jsonLibrary
pcall(function() jsonLibrary = json end)

local function decodeJSON(raw)
    if type(jsonLibrary) == "table" and type(jsonLibrary.decode) == "function" then
        return jsonLibrary.decode(raw)
    end
    return HttpService:JSONDecode(raw)
end

local function encodeJSON(value)
    if type(jsonLibrary) == "table" and type(jsonLibrary.encode) == "function" then
        return jsonLibrary.encode(value)
    end
    return HttpService:JSONEncode(value)
end

local function defaultSavedData()
    return {
        version = SAVE_VERSION,
        selectedSpecies = {},
        customSpecies = {},
        speciesRegions = {},
        activeFishRegion = "All",
        maxEspDistance = 1500,
        clearWaterEnabled = false,
        espEnabled = false,
        baitEspEnabled = false,
        selectedBaits = {},
        guiThemeMode = "Granite",
        showHighlights = true,
        showNames = true,
        showDistance = true,
        tracersEnabled = false,
        tracerFPS = 20,
        tracerOrigin = "Bottom",
        tracerSmoothing = 0.72,
        performanceProfile = "Balanced",
        settings = {
            cornerRadius = 9, panelTransparency = 0.10, font = "Gotham", textScale = 1,
            highContrast = false, compactSidebar = false, animationsEnabled = true,
            animationSpeed = 1, pageTransition = 0.24, hoverEffects = true,
            fishLabelSize = 12, fishLabelWidth = 160, fishLabelOffset = 2.5,
            fishLabelBackground = 0.18, fishLabelStroke = 0.70,
            highlightFill = 0.68, highlightOutline = 0.05,
            baitLabelSize = 11, baitLabelWidth = 178, baitLabelOffset = 2.2,
            tracerThickness = 2, tracerEndpoint = 7, tracerGlowTransparency = 0.72,
            tracerLineTransparency = 0.08, labelCornerRadius = 6,
            showCategoryBadge = true, showRarityBadge = true, showWeightMetadata = true,
            fishColorPreset = "Map", tracerColorPreset = "Map", tracerGradient = false,
            tracerDistanceFade = true, adaptiveTracerLimit = true, tracerMaxTargets = 40,
            rarityFilter = "All", sizeFilter = "All", favoritesOnly = false,
            hideCommon = false, legendaryOnly = false, mythicalOnly = false,
            fishSearch = true, baitColorPreset = "Gold", tracerFadeStart = 0.55,
            tracerFadeEnd = 1, fishLabelAlignment = "Center", tracerPulse = false, favoriteQuickFilter = true, showModelMetadata = false, speciesTracerColor = false,
            favoriteSpecies = {}, espPreset = "Default",
            -- Pack 3: map controls
            autoMapFilter = true, mapRegionOverride = "Auto", mapToastNotifications = true,
            mapShowRegionCounts = true, mapRefreshButton = true, mapAutoSelectOnDetection = true,
            mapShowDetectionStatus = true, mapTrackUnknownRegion = true, mapRescanOnRefresh = true,
            mapKeepManualFilter = false,
            -- Pack 3: Bait ESP controls
            baitSearch = true, baitShowDistance = true, baitLabelShowType = true,
            baitLabelBackground = 0.12, baitHighlightFill = 0.72, baitHighlightOutline = 0.04,
            baitMaxDistance = 1500, baitMaxTargets = 150, baitSelectedOnly = false,
            baitDistanceFade = false,
            -- Pack 3: performance controls
            maxTrackedFish = 400, maxTrackedBaits = 150, scanBatchSize = 120,
            distanceUpdateInterval = 2.25, performanceSafeMode = false,
            -- v2.0.0: weight units, distance formats, label layouts, per-system bait visibility
            tracerFPS = 20, weightUnit = "Auto", distanceFormat = "Full",
            fishLabelLayout = "Standard", baitHighlightsOn = true, baitLabelsOn = true,
            -- v1.9.x visual, convenience and reliability controls
            fishShowDistance = true, fishLabelFade = false, fishOutlineEnabled = true,
            fishFillEnabled = true, baitOutlineEnabled = true, baitFillEnabled = true,
            fishLabelBackgroundEnabled = true, baitLabelBackgroundEnabled = true,
            fishLabelShadow = true, baitLabelShadow = true, showStatusNotifications = true,
            keepPanelOpenOnRespawn = true, rescanAfterRespawn = true, clearStaleOnRefresh = true,
            skipTracerWhenFar = true, tracerDistanceLimit = 2500, hideOffscreenTracers = true,
            reduceEffectsInSafeMode = true, limitLabelUpdates = true, labelUpdateInterval = 0.5,
            showFishCountStatus = true, showBaitCountStatus = true, confirmBeforeUnload = false,
            restoreVisualsOnUnload = true,
        },
    }
end

local savedData = defaultSavedData()
if FILE_STORAGE_AVAILABLE then
    local function readSavedFile(path)
        local ok, raw = pcall(function()
            if type(isfile) == "function" and not isfile(path) then
                return nil
            end
            return readfile(path)
        end)
        if ok and type(raw) == "string" and raw ~= "" then
            return raw
        end
        return nil
    end

    local raw = readSavedFile(DATA_PATH)
    if not raw then
        raw = readSavedFile(LEGACY_DATA_PATH)
        loadedLegacyData = raw ~= nil
    end
    if raw then
        local decodeOk, decoded = pcall(decodeJSON, raw)
        if decodeOk and type(decoded) == "table" then
            savedData = decoded
        else
            warn("[Reel Panel] Saved data could not be decoded; using defaults.")
        end
    end
end

local uiSettings = {}
do
    local defaults = defaultSavedData().settings
    local loaded = type(savedData.settings) == "table" and savedData.settings or {}
    for key, value in pairs(defaults) do
        local candidate = loaded[key]
        uiSettings[key] = candidate ~= nil and type(candidate) == type(value) and candidate or value
    end
    uiSettings.cornerRadius = math.clamp(tonumber(uiSettings.cornerRadius) or 9, 3, 18)
    uiSettings.panelTransparency = math.clamp(tonumber(uiSettings.panelTransparency) or 0.10, 0, 0.35)
    uiSettings.textScale = math.clamp(tonumber(uiSettings.textScale) or 1, 0.8, 1.3)
    uiSettings.animationSpeed = math.clamp(tonumber(uiSettings.animationSpeed) or 1, 0.5, 1.75)
    uiSettings.pageTransition = math.clamp(tonumber(uiSettings.pageTransition) or 0.24, 0.08, 0.5)
    uiSettings.fishLabelSize = math.clamp(math.floor(tonumber(uiSettings.fishLabelSize) or 12), 9, 18)
    uiSettings.fishLabelWidth = math.clamp(math.floor(tonumber(uiSettings.fishLabelWidth) or 160), 120, 240)
    uiSettings.fishLabelOffset = math.clamp(tonumber(uiSettings.fishLabelOffset) or 2.5, 1, 5)
    uiSettings.fishLabelBackground = math.clamp(tonumber(uiSettings.fishLabelBackground) or 0.18, 0, 0.8)
    uiSettings.fishLabelStroke = math.clamp(tonumber(uiSettings.fishLabelStroke) or 0.70, 0, 1)
    uiSettings.highlightFill = math.clamp(tonumber(uiSettings.highlightFill) or 0.68, 0, 1)
    uiSettings.highlightOutline = math.clamp(tonumber(uiSettings.highlightOutline) or 0.05, 0, 1)
    uiSettings.baitLabelSize = math.clamp(math.floor(tonumber(uiSettings.baitLabelSize) or 11), 9, 18)
    uiSettings.baitLabelWidth = math.clamp(math.floor(tonumber(uiSettings.baitLabelWidth) or 178), 120, 260)
    uiSettings.baitLabelOffset = math.clamp(tonumber(uiSettings.baitLabelOffset) or 2.2, 1, 5)
    uiSettings.tracerThickness = math.clamp(math.floor(tonumber(uiSettings.tracerThickness) or 2), 1, 6)
    uiSettings.tracerEndpoint = math.clamp(math.floor(tonumber(uiSettings.tracerEndpoint) or 7), 4, 16)
    uiSettings.tracerGlowTransparency = math.clamp(tonumber(uiSettings.tracerGlowTransparency) or 0.72, 0, 1)
    uiSettings.tracerLineTransparency = math.clamp(tonumber(uiSettings.tracerLineTransparency) or 0.08, 0, 0.8)
    uiSettings.labelCornerRadius = math.clamp(math.floor(tonumber(uiSettings.labelCornerRadius) or 6), 0, 14)
    uiSettings.baitLabelBackground = math.clamp(tonumber(uiSettings.baitLabelBackground) or 0.12, 0, 0.8)
    uiSettings.baitHighlightFill = math.clamp(tonumber(uiSettings.baitHighlightFill) or 0.72, 0, 1)
    uiSettings.baitHighlightOutline = math.clamp(tonumber(uiSettings.baitHighlightOutline) or 0.04, 0, 1)
    uiSettings.baitMaxDistance = math.clamp(math.floor(tonumber(uiSettings.baitMaxDistance) or 1500), 100, 10000)
    uiSettings.baitMaxTargets = math.clamp(math.floor(tonumber(uiSettings.baitMaxTargets) or 150), 10, 500)
    uiSettings.maxTrackedFish = math.clamp(math.floor(tonumber(uiSettings.maxTrackedFish) or 400), 25, 1000)
    uiSettings.maxTrackedBaits = math.clamp(math.floor(tonumber(uiSettings.maxTrackedBaits) or 150), 10, 500)
    uiSettings.scanBatchSize = math.clamp(math.floor(tonumber(uiSettings.scanBatchSize) or 120), 20, 300)
    uiSettings.distanceUpdateInterval = math.clamp(tonumber(uiSettings.distanceUpdateInterval) or 2.25, 0.5, 8)
    if uiSettings.mapRegionOverride ~= "Auto" and uiSettings.mapRegionOverride ~= "Florida" and uiSettings.mapRegionOverride ~= "Japan" then uiSettings.mapRegionOverride = "Auto" end
    uiSettings.tracerMaxTargets = math.clamp(math.floor(tonumber(uiSettings.tracerMaxTargets) or 40), 8, 100)
    uiSettings.tracerFadeStart = math.clamp(tonumber(uiSettings.tracerFadeStart) or 0.55, 0.1, 0.95)
    uiSettings.tracerFadeEnd = math.clamp(tonumber(uiSettings.tracerFadeEnd) or 1, 0.5, 1)
    if uiSettings.tracerFadeEnd <= uiSettings.tracerFadeStart then uiSettings.tracerFadeEnd = 1 end
    if uiSettings.fishColorPreset ~= "Map" and uiSettings.fishColorPreset ~= "Monochrome" and uiSettings.fishColorPreset ~= "Rarity" then uiSettings.fishColorPreset = "Map" end
    if uiSettings.tracerColorPreset ~= "Map" and uiSettings.tracerColorPreset ~= "White" and uiSettings.tracerColorPreset ~= "Gold" and uiSettings.tracerColorPreset ~= "Cyan" and uiSettings.tracerColorPreset ~= "Pink" then uiSettings.tracerColorPreset = "Map" end
    if uiSettings.baitColorPreset ~= "Gold" and uiSettings.baitColorPreset ~= "White" and uiSettings.baitColorPreset ~= "Cyan" then uiSettings.baitColorPreset = "Gold" end
    if uiSettings.rarityFilter ~= "All" and uiSettings.rarityFilter ~= "Common" and uiSettings.rarityFilter ~= "Uncommon" and uiSettings.rarityFilter ~= "Rare" and uiSettings.rarityFilter ~= "Epic" and uiSettings.rarityFilter ~= "Legendary" and uiSettings.rarityFilter ~= "Mythical" then uiSettings.rarityFilter = "All" end
    if uiSettings.sizeFilter ~= "All" and uiSettings.sizeFilter ~= "Small" and uiSettings.sizeFilter ~= "Medium" and uiSettings.sizeFilter ~= "Large" and uiSettings.sizeFilter ~= "Huge" then uiSettings.sizeFilter = "All" end
    if type(uiSettings.favoriteSpecies) ~= "table" then uiSettings.favoriteSpecies = {} end
    if uiSettings.fishLabelAlignment ~= "Center" and uiSettings.fishLabelAlignment ~= "Left" then uiSettings.fishLabelAlignment = "Center" end
    if uiSettings.font ~= "Gotham" and uiSettings.font ~= "SourceSans" and uiSettings.font ~= "Code" then uiSettings.font = "Gotham" end
    -- v2.0.0 validation and migrations
    if loaded.labelDistanceFade == true then uiSettings.fishLabelFade = true end
    if type(loaded.tracerFPS) ~= "number" and type(savedData.tracerFPS) == "number" then
        uiSettings.tracerFPS = math.clamp(math.floor(savedData.tracerFPS), 8, 30)
    end
    uiSettings.tracerFPS = math.clamp(math.floor(tonumber(uiSettings.tracerFPS) or 20), 8, 30)
    uiSettings.labelUpdateInterval = math.clamp(tonumber(uiSettings.labelUpdateInterval) or 0.5, 0.25, 2)
    if uiSettings.weightUnit ~= "Auto" and uiSettings.weightUnit ~= "lb" and uiSettings.weightUnit ~= "kg" then uiSettings.weightUnit = "Auto" end
    if uiSettings.distanceFormat ~= "Full" and uiSettings.distanceFormat ~= "Short" and uiSettings.distanceFormat ~= "Plain" then uiSettings.distanceFormat = "Full" end
    if uiSettings.fishLabelLayout ~= "Standard" and uiSettings.fishLabelLayout ~= "Compact" and uiSettings.fishLabelLayout ~= "Detailed" and uiSettings.fishLabelLayout ~= "Minimal" then uiSettings.fishLabelLayout = "Standard" end
    uiSettings.baitHighlightsOn = uiSettings.baitHighlightsOn ~= false
    uiSettings.baitLabelsOn = uiSettings.baitLabelsOn ~= false
    uiSettings.fishLabelFade = uiSettings.fishLabelFade == true
end

local guiThemeMode = "Granite" -- v1.7.2 keeps the monochrome granite interface and adds persisted visual customization.

local selectedSpecies = {}
local normalizedSpecies = {}
local speciesCache = {}
local customSpecies = {}
local speciesRegions = {}
local activeFishRegion = savedData.activeFishRegion
if activeFishRegion ~= "Florida" and activeFishRegion ~= "Japan" then
    activeFishRegion = "All"
end
local savedClearWaterEnabled = savedData.clearWaterEnabled == true
local savedEspEnabled = savedData.espEnabled == true
local savedBaitEspEnabled = savedData.baitEspEnabled == true
local baitEspEnabled = savedBaitEspEnabled
local selectedBaits = {}
for _, baitName in ipairs(BAIT_NAMES) do
    local savedSelection = nil
    if type(savedData.selectedBaits) == "table" then
        savedSelection = savedData.selectedBaits[baitName]
    end
    if type(savedSelection) == "boolean" then
        selectedBaits[baitName] = savedSelection
    else
        selectedBaits[baitName] = true
    end
end
local MAX_ESP_DISTANCE = math.clamp(tonumber(savedData.maxEspDistance) or 1500, 100, 10000)
local showHighlights = savedData.showHighlights ~= false
local showNames = savedData.showNames ~= false
local showDistance = savedData.showDistance ~= false
tracerEnabled = savedData.tracersEnabled == true
TRACER_FPS = uiSettings.tracerFPS
TRACER_ORIGIN = savedData.tracerOrigin == "Center" and "Center" or "Bottom"
TRACER_SMOOTHNESS = math.clamp(tonumber(savedData.tracerSmoothing) or 0.72, 0.25, 0.92)
do
    -- v2.0.0 profiles replace the old Low-End/Smooth pair.
    local legacyProfiles = { ["Low-End"] = "Low", ["Smooth"] = "High" }
    local rawProfile = legacyProfiles[savedData.performanceProfile] or savedData.performanceProfile
    PERFORMANCE_PROFILE = (rawProfile == "Ultra Low" or rawProfile == "Low" or rawProfile == "Balanced" or rawProfile == "High" or rawProfile == "Custom")
        and rawProfile or "Balanced"
end

-- Restore user-added fish names before building filters.
local baseSpeciesNames = {}
for _, speciesName in ipairs(SPECIES_NAMES) do
    baseSpeciesNames[normalizeName(speciesName)] = true
end
if type(savedData.customSpecies) == "table" then
    for _, rawName in ipairs(savedData.customSpecies) do
        if type(rawName) == "string" then
            local name = rawName:gsub("^%s+", ""):gsub("%s+$", "")
            local normalized = normalizeName(name)
            if name ~= "" and #name <= 48 and not baseSpeciesNames[normalized] then
                local alreadyAdded = false
                for _, existing in ipairs(customSpecies) do
                    if normalizeName(existing) == normalized then
                        alreadyAdded = true
                        break
                    end
                end
                if not alreadyAdded then
                    customSpecies[#customSpecies + 1] = name
                    SPECIES_NAMES[#SPECIES_NAMES + 1] = name
                    baseSpeciesNames[normalized] = true
                end
            end
        end
    end
end

-- Seed only map placements with documented evidence. Other species remain in
-- All Maps until an actual model is observed in Florida or Japan. A species seen
-- in both regions is automatically added to both regional filters.
local DEFAULT_JAPAN_SPECIES = {
    ["Goblin Shark"] = true,
    ["Oarfish"] = true,
}
local DEFAULT_FLORIDA_SPECIES = {
    ["Tarpon"] = true,
    ["Spotted Seatrout"] = true,
    ["Barracuda"] = true,
    ["Crevalle Jack"] = true,
    ["Southern Stingray"] = true,
    ["Bull Shark"] = true,
    ["Shortfin Mako"] = true,
    ["Goliath Grouper"] = true,
    ["Sawfish"] = true,
    ["Peacock Bass"] = true,
    ["Snakehead"] = true,
    ["Arapaima"] = true,
    ["Blue Marlin"] = true,
    ["Striped Marlin"] = true,
    ["Sailfish"] = true,
    ["Mahi-Mahi"] = true,
    ["Yellowfin Tuna"] = true,
    ["Wahoo"] = true,
}
for _, speciesName in ipairs(SPECIES_NAMES) do
    local membership = {
        Florida = DEFAULT_FLORIDA_SPECIES[speciesName] == true,
        Japan = DEFAULT_JAPAN_SPECIES[speciesName] == true,
    }
    local savedMembership = type(savedData.speciesRegions) == "table"
        and savedData.speciesRegions[speciesName] or nil
    if type(savedMembership) == "table" then
        local savedFlorida = savedMembership.Florida == true
        local savedJapan = savedMembership.Japan == true
        if savedFlorida or savedJapan then
            membership.Florida = savedFlorida
            membership.Japan = savedJapan
        end
    end
    speciesRegions[speciesName] = membership
end

local function savePersistentDataNow()
    if not FILE_STORAGE_AVAILABLE then
        return false, "Real file APIs unavailable"
    end

    local selections = {}
    for name, enabled in pairs(selectedSpecies) do
        if type(name) == "string" and type(enabled) == "boolean" then
            selections[name] = enabled
        end
    end

    local baitSelections = {}
    for name, enabled in pairs(selectedBaits) do
        if type(name) == "string" and type(enabled) == "boolean" then
            baitSelections[name] = enabled
        end
    end

    local regionSelections = {}
    for name, membership in pairs(speciesRegions) do
        if type(name) == "string" and type(membership) == "table" then
            regionSelections[name] = {
                Florida = membership.Florida == true,
                Japan = membership.Japan == true,
            }
        end
    end

    local payload = {
        version = SAVE_VERSION,
        selectedSpecies = selections,
        customSpecies = customSpecies,
        speciesRegions = regionSelections,
        activeFishRegion = activeFishRegion,
        selectedBaits = baitSelections,
        baitEspEnabled = baitEspEnabled,
        maxEspDistance = MAX_ESP_DISTANCE,
        clearWaterEnabled = savedClearWaterEnabled,
        espEnabled = espEnabled,
        guiThemeMode = guiThemeMode,
        showHighlights = showHighlights,
        showNames = showNames,
        showDistance = showDistance,
        tracersEnabled = tracerEnabled,
        tracerFPS = TRACER_FPS,
        tracerOrigin = TRACER_ORIGIN,
        tracerSmoothing = TRACER_SMOOTHNESS,
        performanceProfile = PERFORMANCE_PROFILE,
        settings = uiSettings,
    }

    local encodeOk, encoded = pcall(encodeJSON, payload)
    if not encodeOk or type(encoded) ~= "string" then
        return false, "JSON encoding failed"
    end

    local writeOk, writeError = pcall(function()
        if type(makefolder) == "function" and type(isfolder) == "function" then
            if not isfolder(DATA_FOLDER) then
                makefolder(DATA_FOLDER)
            end
        elseif type(makefolder) == "function" then
            pcall(makefolder, DATA_FOLDER)
        end
        writefile(DATA_PATH, encoded)
    end)
    if not writeOk then
        return false, tostring(writeError)
    end
    return true
end

local saveGeneration = 0
local function schedulePersistentSave()
    if not FILE_STORAGE_AVAILABLE then
        return
    end
    saveGeneration += 1
    local generation = saveGeneration
    task.delay(0.45, function()
        if running and generation == saveGeneration then
            local ok, err = savePersistentDataNow()
            if not ok then
                warn("[Reel Panel] Could not save settings: " .. tostring(err))
            end
        end
    end)
end

for _, speciesName in ipairs(SPECIES_NAMES) do
    local savedSelection = nil
    if type(savedData.selectedSpecies) == "table" then
        savedSelection = savedData.selectedSpecies[speciesName]
        -- v1.5.9 exposed "Mako Shark" as a separate filter. Carry that
        -- preference over to the correct canonical name, "Shortfin Mako".
        if speciesName == "Shortfin Mako" and savedSelection == nil then
            savedSelection = savedData.selectedSpecies["Mako Shark"]
        end
    end
    if type(savedSelection) == "boolean" then
        selectedSpecies[speciesName] = savedSelection
    else
        selectedSpecies[speciesName] = true
    end
    table.insert(normalizedSpecies, {
        name = speciesName,
        normalized = normalizeName(speciesName),
    })
end

table.sort(SPECIES_NAMES, function(a, b)
    return string.lower(a) < string.lower(b)
end)

-- Alternate runtime model names used by the experience or catch cards.
local SPECIES_ALIASES = {
    ["Blu3 Marlin"] = "Blue Marlin",
    ["Mahi Mahi"] = "Mahi-Mahi",
    ["Mako Shark"] = "Shortfin Mako",
}
for alias, canonical in pairs(SPECIES_ALIASES) do
    table.insert(normalizedSpecies, {
        name = canonical,
        normalized = normalizeName(alias),
    })
end

-- Match longer names first (for example, Great Barracuda before Barracuda).
table.sort(normalizedSpecies, function(a, b)
    return #a.normalized > #b.normalized
end)

local function getFishSpecies(name)
    name = tostring(name or "")
    local cached = speciesCache[name]
    if cached ~= nil then
        if cached == false then
            return nil
        end
        return cached
    end

    local normalizedName = normalizeName(name)
    if normalizedName == "" or normalizedName:find("fishing", 1, true) then
        speciesCache[name] = false
        return nil
    end

    for _, species in ipairs(normalizedSpecies) do
        if normalizedName == species.normalized
            or normalizedName:find(species.normalized, 1, true) then
            speciesCache[name] = species.name
            return species.name
        end
    end

    speciesCache[name] = false
    return nil
end

-- Bounded metadata search shared by species, bait and weight readers. Reads
-- values from attributes, direct children, and at most two levels of child
-- containers. A recursive FindFirstChild on every part was a measurable cost.
UI.readValueLike = function(child)
    if child:IsA("StringValue") then return child.Value end
    if child:IsA("TextLabel") then return child.Text end
    if child:IsA("NumberValue") or child:IsA("IntValue") then return child.Value end
    return nil
end

UI.searchMetadataChildren = function(instance, keys, depth)
    local budget = 120
    local function search(node, remainingDepth)
        budget -= 1
        if budget < 0 then return nil end
        for _, key in ipairs(keys) do
            local child = node:FindFirstChild(key)
            if child then
                local value = UI.readValueLike(child)
                if type(value) == "string" and value ~= "" then return value end
                if type(value) == "number" then return tostring(value) end
            end
        end
        if remainingDepth <= 0 then return nil end
        for _, child in ipairs(node:GetChildren()) do
            if child:IsA("Model") or child:IsA("Folder") or child:IsA("Configuration") then
                local value = search(child, remainingDepth - 1)
                if value then return value end
            end
        end
        return nil
    end
    return search(instance, depth)
end

local SPECIES_ATTRIBUTE_KEYS = {
    "Species", "FishSpecies", "FishName", "SpeciesName", "FishType", "DisplayName",
}

local function getExplicitSpeciesName(instance)
    for _, key in ipairs(SPECIES_ATTRIBUTE_KEYS) do
        local ok, value = pcall(instance.GetAttribute, instance, key)
        if ok and (type(value) == "string" or type(value) == "number") and value ~= "" then
            return tostring(value)
        end
    end
    return UI.searchMetadataChildren(instance, SPECIES_ATTRIBUTE_KEYS, 2)
end

local function getInstanceMapRegion(instance)
    local cursor = instance
    while cursor and cursor ~= Workspace do
        local directTheme = classifyMapValue(cursor.Name, false)
        if directTheme then
            return directTheme
        end
        local normalizedObjectName = normalizeName(cursor.Name)
        if cursor.Parent == Workspace or MAP_ATTRIBUTE_CARRIERS[normalizedObjectName] then
            local hint = getMapHint(cursor)
            if hint then
                return hint
            end
        end
        cursor = cursor.Parent
    end

    -- UI.detectedMapTheme is the last confirmed map from real evidence. Do not
    -- assign fallback regions until the initial map scan has completed.
    if UI.mapDetectionReady then
        -- The manual override only chooses which filter is displayed. It must
        -- never count as evidence of where a fish actually lives, otherwise an
        -- override mis-tags every known species and saves the wrong data.
        if uiSettings and uiSettings.mapTrackUnknownRegion == false then return nil end
        if UI.detectedMapTheme == "Japan" or UI.detectedMapTheme == "Florida" then
            return UI.detectedMapTheme
        end
        return nil
    end
    return nil
end

local function rememberSpeciesRegion(instance, speciesName, deferUI)
    if not speciesName then
        return false
    end
    local region = getInstanceMapRegion(instance)
    if region ~= "Florida" and region ~= "Japan" then
        return false
    end
    local membership = speciesRegions[speciesName]
    if not membership then
        membership = { Florida = false, Japan = false }
        speciesRegions[speciesName] = membership
    end
    if membership[region] ~= true then
        membership[region] = true
        if not deferUI and UI.updateFishRegionUI then
            UI.updateFishRegionUI()
        end
        schedulePersistentSave()
        return true
    end
    return false
end

local function resolveFishSpecies(instance)
    if not instance then
        return nil
    end

    -- Name first: it is cached and avoids attribute/metadata lookups for the
    -- common case where the model is simply named after the species.
    local matched = getFishSpecies(instance.Name)
    if matched then
        rememberSpeciesRegion(instance, matched)
        return matched
    end

    local explicitName = getExplicitSpeciesName(instance)
    if explicitName then
        local explicitMatch = getFishSpecies(explicitName)
        if explicitMatch then
            rememberSpeciesRegion(instance, explicitMatch)
            return explicitMatch
        end
    end
    return nil
end

local function getAdornee(instance)
    if instance:IsA("BasePart") then
        return instance
    end
    if instance:IsA("Model") then
        if instance.PrimaryPart then
            return instance.PrimaryPart
        end
        return instance:FindFirstChildWhichIsA("BasePart", true)
    end
    return nil
end

-- Fish metadata, weight parsing, colours and label composition -----------------
-- Metadata is read once when a fish enters the tracked set and cached on the
-- entry. Display strings are composed from the cache so unit/layout changes
-- apply instantly without re-reading attributes on every refresh tick.
local function getModelMetadata(instance, keys)
    for _, key in ipairs(keys) do
        local ok, value = pcall(instance.GetAttribute, instance, key)
        if ok and (type(value) == "string" or type(value) == "number") then
            local textValue = tostring(value)
            if textValue ~= "" then return textValue end
        end
    end
    return UI.searchMetadataChildren(instance, keys, 2)
end

UI.KG_PER_POUND = 0.45359237
UI.WEIGHT_SOURCES = {
    { key = "WeightLbs", unit = "lb" },
    { key = "FishWeightLbs", unit = "lb" },
    { key = "WeightLb", unit = "lb" },
    { key = "WeightKg", unit = "kg" },
    { key = "FishWeightKg", unit = "kg" },
    { key = "FishWeight", unit = nil },
    { key = "Weight", unit = nil },
    { key = "WeightValue", unit = nil },
}

-- Returns numeric weight and unit ("lb"/"kg") or nil. Never invents a value:
-- missing, negative, NaN, infinite or non-numeric metadata yields nil.
UI.parseWeightMetadata = function(instance)
    for _, source in ipairs(UI.WEIGHT_SOURCES) do
        local raw = getModelMetadata(instance, { source.key })
        if raw then
            local text = tostring(raw):gsub("^%s+", ""):gsub("%s+$", "")
            local compact = text:gsub(",", "")
            local number = tonumber(compact)
            if number == nil then
                number = tonumber(compact:match("[-+]?%d*%.?%d+") or "")
            end
            if number and number == number and number ~= math.huge and number ~= -math.huge and number >= 0 then
                local lower = string.lower(text)
                local unit = source.unit
                if lower:find("kg", 1, true) then
                    unit = "kg"
                elseif lower:find("lb", 1, true) then
                    unit = "lb"
                elseif not unit then
                    local explicitUnit = getModelMetadata(instance, { "WeightUnit", "FishWeightUnit" })
                    if explicitUnit then
                        local unitLower = string.lower(tostring(explicitUnit))
                        unit = unitLower:find("kg", 1, true) and "kg" or "lb"
                    else
                        -- The game exposes no unit; pounds is the documented default.
                        unit = "lb"
                    end
                end
                return number, unit
            end
        end
    end
    return nil
end

UI.formatWeightText = function(number, unit, unitPreference)
    if unitPreference == "kg" and unit == "lb" then
        number, unit = number * UI.KG_PER_POUND, "kg"
    elseif unitPreference == "lb" and unit == "kg" then
        number, unit = number / UI.KG_PER_POUND, "lb"
    end
    local formatted
    if number >= 100 or number == math.floor(number) then
        formatted = tostring(math.floor(number + 0.5))
    else
        formatted = string.format("%.1f", number)
    end
    if string.sub(formatted, -2) == ".0" then
        formatted = string.sub(formatted, 1, #formatted - 2)
    end
    return formatted .. " " .. (unit == "kg" and "kg" or "lb")
end

local function getFishWeightText(instance)
    local number, unit = UI.parseWeightMetadata(instance)
    if not number then return nil end
    return UI.formatWeightText(number, unit, uiSettings.weightUnit)
end

local function getFishRarity(instance)
    return getModelMetadata(instance, {"Rarity", "FishRarity", "Tier", "Quality"})
end

local function getFishSizeCategory(instance)
    local value = getModelMetadata(instance, {"SizeCategory", "FishSize", "SizeClass"})
    if value then return string.upper(value) end
    return nil -- Do not guess size classes when the game exposes no size metadata.
end

local function getFishPresetColor(instance)
    local preset = uiSettings.fishColorPreset
    local rarity = string.lower(getFishRarity(instance) or "")
    if preset == "Monochrome" then return Color3.fromRGB(225, 230, 236), Color3.fromRGB(255,255,255) end
    if preset == "Rarity" then
        if rarity:find("myth", 1, true) then return Color3.fromRGB(205, 155, 255), Color3.fromRGB(240, 220, 255) end
        if rarity:find("legend", 1, true) then return Color3.fromRGB(255, 190, 70), Color3.fromRGB(255, 235, 170) end
        if rarity:find("epic", 1, true) then return Color3.fromRGB(190, 110, 255), Color3.fromRGB(225, 190, 255) end
        if rarity:find("rare", 1, true) then return Color3.fromRGB(85, 160, 255), Color3.fromRGB(190, 225, 255) end
        return Color3.fromRGB(150, 160, 175), Color3.fromRGB(225, 230, 236)
    end
    if japanThemeActive then return Color3.fromRGB(235,132,190), Color3.fromRGB(255,220,239) end
    return Color3.fromRGB(64,190,255), Color3.fromRGB(225,245,255)
end

local function getTracerPalette(instance)
    if uiSettings.speciesTracerColor and instance then return getFishPresetColor(instance) end
    local preset = uiSettings.tracerColorPreset
    if preset == "White" then return Color3.fromRGB(150,155,165), Color3.fromRGB(245,247,250) end
    if preset == "Gold" then return Color3.fromRGB(155,125,65), Color3.fromRGB(255,225,150) end
    if preset == "Cyan" then return Color3.fromRGB(45,130,145), Color3.fromRGB(145,245,255) end
    if preset == "Pink" then return Color3.fromRGB(145,80,115), Color3.fromRGB(255,190,220) end
    if japanThemeActive then return Color3.fromRGB(255,145,203), Color3.fromRGB(255,220,239) end
    return Color3.fromRGB(35,205,190), Color3.fromRGB(170,255,238)
end

UI.formatDistanceText = function(distance)
    if type(distance) ~= "number" or distance < 0 then
        return nil
    end
    local style = uiSettings.distanceFormat
    if style == "Short" then
        if distance >= 1000 then
            return string.format("%.1fk studs", distance / 1000)
        end
        return tostring(distance) .. " studs"
    elseif style == "Plain" then
        return tostring(distance)
    end
    return string.format("%d studs", distance)
end

UI.computeFishMeta = function(instance)
    local weightNumber, weightUnit = UI.parseWeightMetadata(instance)
    return {
        rarity = getFishRarity(instance),
        size = getFishSizeCategory(instance),
        weightNumber = weightNumber,
        weightUnit = weightUnit,
    }
end

-- Layouts:
--   Standard - respects the individual badge/distance settings (v1.9.x behaviour)
--   Detailed - always shows rarity + category when the model exposes them
--   Compact  - species + distance only
--   Minimal  - species only
UI.composeFishLabel = function(entry, distance)
    local text = entry.species or "Fish"
    local meta = entry.meta
    local layout = uiSettings.fishLabelLayout
    if layout ~= "Minimal" and layout ~= "Compact" and meta then
        local detailed = layout == "Detailed"
        local rarity = (detailed or (uiSettings.showModelMetadata and uiSettings.showRarityBadge)) and meta.rarity or nil
        local size = (detailed or (uiSettings.showModelMetadata and uiSettings.showCategoryBadge)) and meta.size or nil
        if rarity then text ..= "  ·  " .. string.upper(rarity) end
        if size then text ..= "  ·  " .. size end
        -- Weight display stays independent of rarity/size metadata settings.
        if uiSettings.showWeightMetadata and meta.weightNumber then
            text ..= "  ·  " .. UI.formatWeightText(meta.weightNumber, meta.weightUnit, uiSettings.weightUnit)
        end
    end
    if showDistance and uiSettings.fishShowDistance ~= false then
        local dist = distance
        if dist == nil then dist = entry.lastDistance end
        local distText = UI.formatDistanceText(dist)
        if distText then text ..= "  |  " .. distText end
    end
    return text
end

UI.composeBaitLabel = function(entry, distance)
    local text = (uiSettings.baitLabelShowType == false) and "BAIT" or ("BAIT  ·  " .. tostring(entry.baitType or "?"))
    if uiSettings.baitShowDistance ~= false and showDistance then
        local dist = distance
        if dist == nil then dist = entry.lastDistance end
        local distText = UI.formatDistanceText(dist)
        if distText then text ..= "  ·  " .. distText end
    end
    return text
end

UI.applyFishLabelText = function(entry, distance)
    local label = entry.label
    if not label then return end
    local wanted = UI.composeFishLabel(entry, distance)
    if entry.lastLabelText ~= wanted then
        entry.lastLabelText = wanted
        label.Text = wanted
    end
end

UI.applyBaitLabelText = function(entry, distance)
    local label = entry.label
    if not label then return end
    local wanted = UI.composeBaitLabel(entry, distance)
    if entry.lastLabelText ~= wanted then
        entry.lastLabelText = wanted
        label.Text = wanted
    end
end

-- True when safe mode should also suppress decorative effects.
UI.effectsReduced = function()
    return uiSettings.performanceSafeMode == true and uiSettings.reduceEffectsInSafeMode ~= false
end

UI.getBaitColors = function()
    local preset = uiSettings.baitColorPreset
    if preset == "White" then
        return Color3.fromRGB(190, 195, 205), Color3.fromRGB(255, 255, 255)
    elseif preset == "Cyan" then
        return Color3.fromRGB(45, 125, 140), Color3.fromRGB(150, 245, 255)
    end
    return Color3.fromRGB(155, 125, 65), Color3.fromRGB(225, 225, 150)
end

UI.applyBaitColor = function(entry)
    if not entry or not entry.highlight then return end
    local fill, outline = UI.getBaitColors()
    entry.highlight.FillColor = fill
    entry.highlight.OutlineColor = outline
    entry.highlight.FillTransparency = uiSettings.baitFillEnabled == false and 1 or (uiSettings.baitHighlightFill or 0.72)
    entry.highlight.OutlineTransparency = uiSettings.baitOutlineEnabled == false and 1 or (uiSettings.baitHighlightOutline or 0.04)
end


-- Bait ESP is independent from Fish ESP. It only matches the five bait types
-- listed in the user's screenshot and only highlights client-replicated models.
local BAIT_ATTRIBUTE_KEYS = { "BaitType", "BaitName", "BaitItem" }
local normalizedBaits = {}
for _, baitName in ipairs(BAIT_NAMES) do
    normalizedBaits[#normalizedBaits + 1] = {
        name = baitName,
        normalized = normalizeName(baitName),
    }
end

table.sort(normalizedBaits, function(a, b)
    return #a.normalized > #b.normalized
end)

local function matchBaitName(rawName)
    local normalized = normalizeName(rawName)
    if normalized == "" then
        return nil
    end
    for _, bait in ipairs(normalizedBaits) do
        if normalized == bait.normalized or normalized:find(bait.normalized, 1, true) then
            return bait.name
        end
    end
    return nil
end

local function getExplicitBaitName(instance)
    for _, key in ipairs(BAIT_ATTRIBUTE_KEYS) do
        local ok, value = pcall(instance.GetAttribute, instance, key)
        if ok and (type(value) == "string" or type(value) == "number") and value ~= "" then
            return tostring(value)
        end
    end
    return UI.searchMetadataChildren(instance, BAIT_ATTRIBUTE_KEYS, 1)
end

local function resolveBaitType(instance)
    if not instance or not (instance:IsA("Model") or instance:IsA("BasePart")) then
        return nil
    end
    local explicit = getExplicitBaitName(instance)
    return matchBaitName(explicit) or matchBaitName(instance.Name)
end

local function getBaitModelAncestor(instance)
    local parent = instance.Parent
    while parent and parent ~= Workspace do
        if parent:IsA("Model") and resolveBaitType(parent) then
            return parent
        end
        parent = parent.Parent
    end
    return nil
end

local function clearBaitESP(instance)
    local entry = trackedBaits[instance]
    if not entry then
        return
    end
    if entry.highlight then
        pcall(function() entry.highlight:Destroy() end)
    end
    if entry.billboard then
        pcall(function() entry.billboard:Destroy() end)
    end
    if entry.adornee and trackedBaitsByAdornee[entry.adornee] == instance then
        trackedBaitsByAdornee[entry.adornee] = nil
    end
    trackedBaits[instance] = nil
    trackedBaitCount = math.max(0, trackedBaitCount - 1)
    if updateBaitStatus then
        pcall(updateBaitStatus)
    end
end

local function clearAllBaitESP()
    local toClear = {}
    for instance in pairs(trackedBaits) do
        toClear[#toClear + 1] = instance
    end
    for _, instance in ipairs(toClear) do
        clearBaitESP(instance)
    end
end

UI.effectiveBaitCap = function()
    local cap = math.min(uiSettings.baitMaxTargets or 150, uiSettings.maxTrackedBaits or 150)
    if uiSettings.performanceSafeMode then cap = math.min(cap, 75) end
    return math.max(1, cap)
end

local function addBaitESP(instance)
    if trackedBaits[instance] or not instance or not instance.Parent then
        return false
    end
    if not (instance:IsA("Model") or instance:IsA("BasePart")) then
        return false
    end
    if trackedBaitCount >= UI.effectiveBaitCap() then return false end
    local baitType = resolveBaitType(instance)
    if baitType then
        knownBaitCandidates[instance] = baitType
    end
    if not baitType or not selectedBaits[baitType] or getBaitModelAncestor(instance) then
        return false
    end
    local adornee = getAdornee(instance)
    if not adornee then
        return false
    end

    local highlight = Instance.new("Highlight")
    highlight.Name = "ReelPanel_BaitHighlight"
    highlight.Adornee = instance
    highlight.DepthMode = Enum.HighlightDepthMode.AlwaysOnTop
    highlight.Enabled = showHighlights and uiSettings.baitHighlightsOn ~= false
    local baitFillColor, baitOutlineColor = UI.getBaitColors()
    highlight.FillColor = baitFillColor
    highlight.OutlineColor = baitOutlineColor
    highlight.FillTransparency = uiSettings.baitFillEnabled == false and 1 or (uiSettings.baitHighlightFill or 0.72)
    highlight.OutlineTransparency = uiSettings.baitOutlineEnabled == false and 1 or (uiSettings.baitHighlightOutline or 0.04)
    highlight.Parent = Workspace

    local billboard = Instance.new("BillboardGui")
    billboard.Name = "ReelPanel_BaitLabel"
    billboard.Adornee = adornee
    billboard.AlwaysOnTop = true
    billboard.Size = UDim2.fromOffset(uiSettings.baitLabelWidth, 30)
    billboard.StudsOffset = Vector3.new(0, uiSettings.baitLabelOffset, 0)
    billboard.MaxDistance = math.min(MAX_ESP_DISTANCE, uiSettings.baitMaxDistance or MAX_ESP_DISTANCE)
    billboard.Enabled = showNames and uiSettings.baitLabelsOn ~= false
    billboard.Parent = adornee

    local label = Instance.new("TextLabel")
    label.Name = "BaitLabel"
    label.BackgroundColor3 = Color3.fromRGB(12, 42, 44)
    label.BackgroundTransparency = uiSettings.baitLabelBackgroundEnabled == false and 1 or (uiSettings.baitLabelBackground or 0.12)
    label.BorderSizePixel = 0
    label.Size = UDim2.fromScale(1, 1)
    label.Font = Enum.Font.GothamBold
    label.TextColor3 = Color3.fromRGB(255, 222, 163)
    label.TextSize = uiSettings.baitLabelSize
    label.TextStrokeTransparency = uiSettings.baitLabelShadow == false and 1 or 0.72
    label.Text = "BAIT"
    label.Parent = billboard
    local labelCorner = Instance.new("UICorner")
    labelCorner.CornerRadius = UDim.new(0, uiSettings.labelCornerRadius)
    labelCorner.Parent = label

    local entry = {
        highlight = highlight,
        billboard = billboard,
        label = label,
        adornee = adornee,
        baitType = baitType,
        lastDistance = nil,
        lastLabelText = nil,
    }
    trackedBaits[instance] = entry
    UI.applyBaitLabelText(entry)
    trackedBaitsByAdornee[adornee] = instance
    trackedBaitCount += 1
    if updateBaitStatus then
        pcall(updateBaitStatus)
    end
    return true
end

local function scanBaits()
    baitScanGeneration += 1
    local thisGeneration = baitScanGeneration
    task.spawn(function()
        local visited = 0
        if candidateIndexReady then
            local candidates = {}
            for instance, baitType in pairs(knownBaitCandidates) do
                if not instance.Parent then
                    knownBaitCandidates[instance] = nil
                elseif selectedBaits[baitType] then
                    candidates[#candidates + 1] = instance
                end
            end
            for _, instance in ipairs(candidates) do
                if not running or not baitEspEnabled or thisGeneration ~= baitScanGeneration then
                    return
                end
                addBaitESP(instance)
                visited += 1
                if visited % SCAN_BATCH_SIZE == 0 then
                    task.wait()
                end
            end
        else
            local stack = {}
            local roots = Workspace:GetChildren()
            for index = #roots, 1, -1 do
                stack[#stack + 1] = roots[index]
            end
            while #stack > 0 do
                if not running or not baitEspEnabled or thisGeneration ~= baitScanGeneration then
                    return
                end
                local instance = stack[#stack]
                stack[#stack] = nil
                if instance.Parent then
                    if instance:IsA("Model") then
                        local baitType = resolveBaitType(instance)
                        if baitType then
                            knownBaitCandidates[instance] = baitType
                            if selectedBaits[baitType] then addBaitESP(instance) end
                        else
                            local children = instance:GetChildren()
                            for index = #children, 1, -1 do
                                stack[#stack + 1] = children[index]
                            end
                        end
                    elseif instance:IsA("BasePart") then
                        local baitAncestor = getBaitModelAncestor(instance)
                        local candidate = baitAncestor or instance
                        local baitType = resolveBaitType(candidate)
                        if baitType then
                            knownBaitCandidates[candidate] = baitType
                            if selectedBaits[baitType] then addBaitESP(candidate) end
                        end
                    else
                        local children = instance:GetChildren()
                        for index = #children, 1, -1 do
                            stack[#stack + 1] = children[index]
                        end
                    end
                    visited += 1
                    if visited % SCAN_BATCH_SIZE == 0 then task.wait() end
                end
            end
        end
        if running and baitEspEnabled and thisGeneration == baitScanGeneration then
            if updateBaitStatus then updateBaitStatus() end
        end
    end)
end

local function updateBaitDistances()
    local root = getRootPart()
    if not root then
        return
    end
    local rootPosition = root.Position
    local baitDistanceLimit = math.min(MAX_ESP_DISTANCE, uiSettings.baitMaxDistance or MAX_ESP_DISTANCE)
    local maxDistanceSquared = baitDistanceLimit * baitDistanceLimit
    local stale = {}
    local now = os.clock()
    local labelInterval = uiSettings.labelUpdateInterval or 0.5
    for instance, entry in pairs(trackedBaits) do
        if not instance.Parent or not entry.adornee or not entry.adornee.Parent then
            stale[#stale + 1] = instance
        else
            local offset = rootPosition - entry.adornee.Position
            local distanceSquared = offset:Dot(offset)
            local inRange = distanceSquared <= maxDistanceSquared
            local highlightOn = showHighlights and uiSettings.baitHighlightsOn ~= false and inRange
            local labelOn = showNames and uiSettings.baitLabelsOn ~= false and inRange
            if entry.highlight and entry.highlight.Enabled ~= highlightOn then
                entry.highlight.Enabled = highlightOn
            end
            if entry.billboard and entry.billboard.Enabled ~= labelOn then
                entry.billboard.Enabled = labelOn
            end
            local distance = inRange and math.floor(math.sqrt(distanceSquared) + 0.5) or -1
            entry.lastDistance = distance
            local allowLabel = true
            if uiSettings.limitLabelUpdates and entry.lastLabelUpdate and now - entry.lastLabelUpdate < labelInterval then
                allowLabel = false
            end
            if allowLabel then
                entry.lastLabelUpdate = now
                UI.applyBaitLabelText(entry, distance)
            end
            if entry.label then
                if uiSettings.baitDistanceFade and distance >= 0 then
                    local fade = math.clamp(distance / math.max(1, baitDistanceLimit), 0, 1)
                    entry.label.TextTransparency = fade * 0.75
                else
                    entry.label.TextTransparency = 0
                end
            end
        end
    end
    for _, instance in ipairs(stale) do
        clearBaitESP(instance)
    end
end

local function getFishModelAncestor(instance)
    local parent = instance.Parent
    while parent and parent ~= Workspace do
        if parent:IsA("Model") and resolveFishSpecies(parent) then
            return parent
        end
        parent = parent.Parent
    end
    return nil
end

local function hasFishModelAncestor(instance)
    return getFishModelAncestor(instance) ~= nil
end

local function hideTracer(entry)
    if not entry then return end
    if entry.tracerGlow and entry.tracerGlow.Visible then entry.tracerGlow.Visible = false end
    if entry.tracerLine and entry.tracerLine.Visible then entry.tracerLine.Visible = false end
    if entry.tracerDot and entry.tracerDot.Visible then entry.tracerDot.Visible = false end
    -- Drop stale screen coordinates so re-entering fish snap to the live camera position.
    entry.tracerScreenPosition = nil
    entry.tracerLastUpdate = nil
end

local function destroyTracer(entry)
    if not entry then return end
    entry.tracerScreenPosition = nil
    entry.tracerLastUpdate = nil
    for _, key in ipairs({"tracerGlow", "tracerLine", "tracerDot"}) do
        local object = entry[key]
        if object then
            pcall(function() object:Destroy() end)
            entry[key] = nil
        end
    end
end

local function createTracer(entry)
    if not tracerEnabled or not tracerLayer or not entry or entry.tracerLine then
        return
    end
    local outerColor, innerColor = getTracerPalette(entry.instance)

    local glow = Instance.new("Frame")
    glow.Name = "TracerGlow"
    glow.AnchorPoint = Vector2.new(0.5, 0.5)
    glow.BackgroundColor3 = outerColor
    glow.BackgroundTransparency = uiSettings.tracerGlowTransparency
    glow.BorderSizePixel = 0
    glow.Size = UDim2.fromOffset(0, uiSettings.tracerThickness + 4)
    glow.Visible = false
    glow.ZIndex = 2
    glow.Parent = tracerLayer
    local glowCorner = Instance.new("UICorner")
    glowCorner.CornerRadius = UDim.new(1, 0)
    glowCorner.Parent = glow

    local line = Instance.new("Frame")
    line.Name = "TracerLine"
    line.AnchorPoint = Vector2.new(0.5, 0.5)
    line.BackgroundColor3 = innerColor
    line.BackgroundTransparency = uiSettings.tracerLineTransparency
    line.BorderSizePixel = 0
    line.Size = UDim2.fromOffset(0, uiSettings.tracerThickness)
    line.Visible = false
    line.ZIndex = 3
    line.Parent = tracerLayer
    local lineCorner = Instance.new("UICorner")
    lineCorner.CornerRadius = UDim.new(1, 0)
    lineCorner.Parent = line
    -- The gradient is created once and toggled through Enabled so gradient or
    -- palette changes never destroy and rebuild tracer instances.
    local gradient = Instance.new("UIGradient")
    gradient.Name = "TracerGradient"
    gradient.Color = ColorSequence.new({ColorSequenceKeypoint.new(0, outerColor), ColorSequenceKeypoint.new(1, innerColor)})
    gradient.Enabled = uiSettings.tracerGradient == true and not UI.effectsReduced()
    gradient.Parent = line

    local dot = Instance.new("Frame")
    dot.Name = "TracerEndpoint"
    dot.AnchorPoint = Vector2.new(0.5, 0.5)
    dot.BackgroundColor3 = innerColor
    dot.BackgroundTransparency = 0.05
    dot.BorderSizePixel = 0
    dot.Size = UDim2.fromOffset(uiSettings.tracerEndpoint, uiSettings.tracerEndpoint)
    dot.Visible = false
    dot.ZIndex = 4
    dot.Parent = tracerLayer
    local dotCorner = Instance.new("UICorner")
    dotCorner.CornerRadius = UDim.new(1, 0)
    dotCorner.Parent = dot

    entry.tracerGlow = glow
    entry.tracerLine = line
    entry.tracerDot = dot
end

-- Applies palette, thickness and transparency in place. Safe to call often.
local function applyTracerStyle(entry)
    if not entry then return end
    local outerColor, innerColor = getTracerPalette(entry.instance)
    if entry.tracerGlow then
        entry.tracerGlow.BackgroundColor3 = outerColor
        entry.tracerGlow.BackgroundTransparency = uiSettings.tracerGlowTransparency
        entry.tracerGlow.Size = UDim2.fromOffset(entry.tracerGlow.Size.X.Offset, uiSettings.tracerThickness + 4)
    end
    if entry.tracerLine then
        entry.tracerLine.BackgroundColor3 = innerColor
        entry.tracerLine.BackgroundTransparency = uiSettings.tracerLineTransparency
        entry.tracerLine.Size = UDim2.fromOffset(entry.tracerLine.Size.X.Offset, uiSettings.tracerThickness)
        local gradient = entry.tracerLine:FindFirstChild("TracerGradient")
        if gradient then
            gradient.Color = ColorSequence.new({ColorSequenceKeypoint.new(0, outerColor), ColorSequenceKeypoint.new(1, innerColor)})
            gradient.Enabled = uiSettings.tracerGradient == true and not UI.effectsReduced()
        end
    end
    if entry.tracerDot then
        entry.tracerDot.BackgroundColor3 = innerColor
        entry.tracerDot.Size = UDim2.fromOffset(uiSettings.tracerEndpoint, uiSettings.tracerEndpoint)
    end
end

local function updateTracerPalette()
    for _, entry in pairs(tracked) do
        applyTracerStyle(entry)
    end
end

local function clearESP(instance)
    local entry = tracked[instance]
    if not entry then
        return
    end
    if entry.highlight then
        pcall(function() entry.highlight:Destroy() end)
    end
    if entry.billboard then
        pcall(function() entry.billboard:Destroy() end)
    end
    destroyTracer(entry)
    if entry.adornee and trackedByAdornee[entry.adornee] == instance then
        trackedByAdornee[entry.adornee] = nil
    end
    tracked[instance] = nil
    trackedCount = math.max(0, trackedCount - 1)
end

local function clearAllESP()
    local toClear = {}
    for instance in pairs(tracked) do
        table.insert(toClear, instance)
    end
    for _, instance in ipairs(toClear) do
        clearESP(instance)
    end
end

UI.fishPassesFilters = function(speciesName, meta)
    if not selectedSpecies[speciesName] then return false end
    local rarityValue = string.lower(meta and meta.rarity or "")
    local sizeValue = string.upper(meta and meta.size or "")
    if rarityValue ~= "" then
        if uiSettings.legendaryOnly and not rarityValue:find("legend", 1, true) then return false end
        if uiSettings.mythicalOnly and not rarityValue:find("myth", 1, true) then return false end
        if uiSettings.hideCommon and rarityValue:find("common", 1, true) then return false end
        if uiSettings.rarityFilter ~= "All" and rarityValue ~= string.lower(uiSettings.rarityFilter) then return false end
    end
    if sizeValue ~= "" and uiSettings.sizeFilter ~= "All" and sizeValue ~= string.upper(uiSettings.sizeFilter) then return false end
    return true
end

UI.effectiveFishCap = function()
    local cap = uiSettings.maxTrackedFish or 400
    if uiSettings.performanceSafeMode then cap = math.min(cap, 200) end
    return math.max(1, cap)
end

local function addESP(instance)
    if tracked[instance] or not instance or not instance.Parent then
        return false
    end
    if not (instance:IsA("Model") or instance:IsA("BasePart")) then
        return false
    end
    if trackedCount >= UI.effectiveFishCap() then return false end
    local speciesName = resolveFishSpecies(instance)
    if speciesName then
        knownFishCandidates[instance] = speciesName
    end
    if not speciesName or not selectedSpecies[speciesName] or hasFishModelAncestor(instance) then
        return false
    end
    local meta = UI.computeFishMeta(instance)
    if not UI.fishPassesFilters(speciesName, meta) then
        return false
    end

    local adornee = getAdornee(instance)
    if not adornee then
        return false
    end

    local highlight = Instance.new("Highlight")
    highlight.Name = "ReelPanel_FishESP"
    highlight.Adornee = instance
    highlight.DepthMode = Enum.HighlightDepthMode.AlwaysOnTop
    highlight.Enabled = showHighlights
    local fishFillColor, fishOutlineColor = getFishPresetColor(instance)
    highlight.FillColor = fishFillColor
    highlight.OutlineColor = fishOutlineColor
    highlight.FillTransparency = uiSettings.fishFillEnabled == false and 1 or uiSettings.highlightFill
    highlight.OutlineTransparency = uiSettings.fishOutlineEnabled == false and 1 or uiSettings.highlightOutline
    highlight.Parent = Workspace

    local billboard = Instance.new("BillboardGui")
    billboard.Name = "ReelPanel_FishLabel"
    billboard.Adornee = adornee
    billboard.AlwaysOnTop = true
    billboard.Size = UDim2.fromOffset(uiSettings.fishLabelWidth, 34)
    billboard.StudsOffset = Vector3.new(0, uiSettings.fishLabelOffset, 0)
    billboard.MaxDistance = MAX_ESP_DISTANCE
    billboard.Enabled = showNames
    billboard.Parent = adornee

    local label = Instance.new("TextLabel")
    label.Name = "Label"
    label.BackgroundColor3 = Color3.fromRGB(13, 19, 29)
    label.BackgroundTransparency = uiSettings.fishLabelBackgroundEnabled == false and 1 or uiSettings.fishLabelBackground
    label.BorderSizePixel = 0
    label.Size = UDim2.fromScale(1, 1)
    label.Font = Enum.Font.GothamSemibold
    label.TextColor3 = Color3.fromRGB(225, 245, 255)
    label.TextSize = uiSettings.fishLabelSize
    label.TextStrokeTransparency = uiSettings.fishLabelShadow == false and 1 or uiSettings.fishLabelStroke
    label.TextXAlignment = uiSettings.fishLabelAlignment == "Left" and Enum.TextXAlignment.Left or Enum.TextXAlignment.Center
    label.Parent = billboard

    local corner = Instance.new("UICorner")
    corner.CornerRadius = UDim.new(0, uiSettings.labelCornerRadius)
    corner.Parent = label

    local entry = {
        highlight = highlight,
        billboard = billboard,
        label = label,
        adornee = adornee,
        species = speciesName,
        instance = instance,
        meta = meta,
        lastDistance = nil,
        lastLabelText = nil,
        lastLabelUpdate = nil,
        inRange = true,
    }
    tracked[instance] = entry
    UI.applyFishLabelText(entry)
    if tracerEnabled then createTracer(entry) end
    trackedByAdornee[adornee] = instance
    trackedCount = trackedCount + 1
    return true
end

getRootPart = function()
    local character = LocalPlayer.Character
    if not character then
        return nil
    end
    return character:FindFirstChild("HumanoidRootPart")
        or character:FindFirstChildWhichIsA("BasePart")
end

local function updateStatus()
    if status and status.Parent and espEnabled then
        if uiSettings.showFishCountStatus ~= false then
            status.Text = string.format("ESP active. Tracking %d fish objects.", trackedCount)
        else
            status.Text = "ESP active."
        end
    end
    if UI.updateOverviewStats then UI.updateOverviewStats() end
end

local function scanFish()
    scanGeneration += 1
    local thisGeneration = scanGeneration

    if status and status.Parent then
        status.Text = "ESP active. Checking indexed fish..."
    end

    task.spawn(function()
        local visited = 0
        if candidateIndexReady then
            -- Reuse the candidate index instead of walking every Workspace descendant
            -- whenever a filter is changed or ESP is toggled back on.
            local candidates = {}
            for instance, speciesName in pairs(knownFishCandidates) do
                if not instance.Parent then
                    knownFishCandidates[instance] = nil
                elseif selectedSpecies[speciesName] then
                    candidates[#candidates + 1] = instance
                end
            end
            for _, instance in ipairs(candidates) do
                if not running or not espEnabled or thisGeneration ~= scanGeneration then
                    return
                end
                addESP(instance)
                visited += 1
                if visited % SCAN_BATCH_SIZE == 0 then
                    task.wait()
                end
            end
        else
            -- Startup fallback while the first batched census is still running.
            local stack = {}
            local roots = Workspace:GetChildren()
            for index = #roots, 1, -1 do
                stack[#stack + 1] = roots[index]
            end
            while #stack > 0 do
                if not running or not espEnabled or thisGeneration ~= scanGeneration then
                    return
                end
                local instance = stack[#stack]
                stack[#stack] = nil
                if instance.Parent then
                    if instance:IsA("Model") then
                        local speciesName = resolveFishSpecies(instance)
                        if speciesName then
                            knownFishCandidates[instance] = speciesName
                            if selectedSpecies[speciesName] then
                                addESP(instance)
                            end
                        else
                            local children = instance:GetChildren()
                            for index = #children, 1, -1 do
                                stack[#stack + 1] = children[index]
                            end
                        end
                    elseif instance:IsA("BasePart") then
                        local fishAncestor = getFishModelAncestor(instance)
                        local candidate = fishAncestor or instance
                        local speciesName = resolveFishSpecies(candidate)
                        if speciesName then
                            knownFishCandidates[candidate] = speciesName
                            if selectedSpecies[speciesName] then
                                addESP(candidate)
                            end
                        end
                    else
                        local children = instance:GetChildren()
                        for index = #children, 1, -1 do
                            stack[#stack + 1] = children[index]
                        end
                    end
                    visited += 1
                    if visited % SCAN_BATCH_SIZE == 0 then
                        task.wait()
                    end
                end
            end
        end
        if running and espEnabled and thisGeneration == scanGeneration then
            updateStatus()
        end
    end)
end

local function updateDistances()
    local root = getRootPart()
    if not root then
        return
    end

    local rootPosition = root.Position
    local maxDistanceSquared = MAX_ESP_DISTANCE * MAX_ESP_DISTANCE
    local stale = {}
    local now = os.clock()
    local labelInterval = uiSettings.labelUpdateInterval or 0.5

    for instance, entry in pairs(tracked) do
        if not instance.Parent or not entry.adornee or not entry.adornee.Parent then
            stale[#stale + 1] = instance
        else
            local offset = rootPosition - entry.adornee.Position
            local distanceSquared = offset:Dot(offset)
            local inRange = distanceSquared <= maxDistanceSquared

            entry.inRange = inRange
            local highlightOn = showHighlights and inRange
            local labelOn = showNames and inRange
            if entry.highlight and entry.highlight.Enabled ~= highlightOn then
                entry.highlight.Enabled = highlightOn
            end
            if entry.billboard and entry.billboard.Enabled ~= labelOn then
                entry.billboard.Enabled = labelOn
            end

            local distance = inRange and math.floor(math.sqrt(distanceSquared) + 0.5) or -1
            entry.lastDistance = distance

            local allowLabel = true
            if uiSettings.limitLabelUpdates and entry.lastLabelUpdate and now - entry.lastLabelUpdate < labelInterval then
                allowLabel = false
            end
            if allowLabel then
                entry.lastLabelUpdate = now
                UI.applyFishLabelText(entry, distance)
            end

            if entry.label then
                if uiSettings.fishLabelFade and not UI.effectsReduced() and distance >= 0 then
                    entry.label.TextTransparency = math.clamp(distance / math.max(1, MAX_ESP_DISTANCE), 0, 0.75)
                else
                    entry.label.TextTransparency = 0
                end
            end
        end
    end

    for _, instance in ipairs(stale) do
        clearESP(instance)
    end
end


UI.computeTracerCap = function()
    local cap = uiSettings.tracerMaxTargets or 40
    if uiSettings.performanceSafeMode and uiSettings.reduceEffectsInSafeMode ~= false then
        cap = math.min(cap, 12)
    end
    if uiSettings.adaptiveTracerLimit then
        -- Rein in the tracer count when a lot of fish are tracked so lower-end
        -- machines keep a responsive overlay.
        local pressure = math.clamp((trackedCount - 120) / 480, 0, 0.5)
        cap = math.max(6, math.floor(cap * (1 - pressure) + 0.5))
    end
    return math.max(1, cap)
end

UI.tracerOrder = {}
local function compareTracerCandidates(a, b)
    return tracerCandidates[a].distanceSquared < tracerCandidates[b].distanceSquared
end

local function updateTracers()
    if not running or not espEnabled or not tracerEnabled or not tracerLayer then
        return
    end
    local camera = Workspace.CurrentCamera
    if not camera then return end

    local root = getRootPart and getRootPart() or nil
    local rootPosition = root and root.Position or nil
    local viewport = camera.ViewportSize
    local startPoint = TRACER_ORIGIN == "Center"
        and Vector2.new(viewport.X * 0.5, viewport.Y * 0.5)
        or Vector2.new(viewport.X * 0.5, viewport.Y - 24)
    local tracerRange = MAX_ESP_DISTANCE
    if uiSettings.skipTracerWhenFar then
        tracerRange = math.min(tracerRange, uiSettings.tracerDistanceLimit or 2500)
    end
    local maxDistanceSquared = tracerRange * tracerRange
    local hideOffscreen = uiSettings.hideOffscreenTracers ~= false

    -- Gather visible fish first; nearest fish get tracer slots consistently
    -- instead of depending on the iteration order of a Lua dictionary. Records
    -- are pooled so a 20-30 FPS loop does not allocate a table per target.
    local count = 0
    for instance, entry in pairs(tracked) do
        if not instance.Parent or not entry.adornee or not entry.adornee.Parent then
            hideTracer(entry)
        else
            local worldPosition = entry.adornee.Position
            local distanceSquared = 0
            local withinRange = true
            if rootPosition then
                local offset = rootPosition - worldPosition
                distanceSquared = offset:Dot(offset)
                withinRange = distanceSquared <= maxDistanceSquared
            end
            if withinRange then
                local screenPoint, onScreen = camera:WorldToViewportPoint(worldPosition)
                if not rootPosition then
                    distanceSquared = screenPoint.Z * screenPoint.Z
                end
                if screenPoint.Z <= 0 then
                    hideTracer(entry)
                else
                    local visible = onScreen
                        and screenPoint.X >= 0 and screenPoint.X <= viewport.X
                        and screenPoint.Y >= 0 and screenPoint.Y <= viewport.Y
                    local point
                    if visible then
                        point = Vector2.new(screenPoint.X, screenPoint.Y)
                    elseif not hideOffscreen then
                        -- Edge-pinned tracers indicate the direction of off-screen fish.
                        point = Vector2.new(
                            math.clamp(screenPoint.X, 0, viewport.X),
                            math.clamp(screenPoint.Y, 0, viewport.Y)
                        )
                    end
                    if point then
                        count += 1
                        local record = tracerCandidates[count]
                        if not record then
                            record = {}
                            tracerCandidates[count] = record
                        end
                        record.entry = entry
                        record.point = point
                        record.distanceSquared = distanceSquared
                        UI.tracerOrder[count] = count
                    else
                        hideTracer(entry)
                    end
                end
            else
                hideTracer(entry)
            end
        end
    end
    for index = count + 1, #UI.tracerOrder do
        UI.tracerOrder[index] = nil
    end
    for index = count + 1, #tracerCandidates do
        tracerCandidates[index].entry = nil
    end
    table.sort(UI.tracerOrder, compareTracerCandidates)

    local now = os.clock()
    local smoothingRate = 5 + ((1 - TRACER_SMOOTHNESS) * 22)
    local limit = math.min(count, UI.computeTracerCap())
    local reduced = UI.effectsReduced()
    local lineThickness = uiSettings.tracerThickness
    for orderIndex = 1, count do
        local candidate = tracerCandidates[UI.tracerOrder[orderIndex]]
        local entry = candidate.entry
        if orderIndex <= limit then
            createTracer(entry)
            if entry.tracerLine and entry.tracerGlow and entry.tracerDot then
                local rawPoint = candidate.point
                local previousPoint = entry.tracerScreenPosition
                local endPoint = rawPoint
                if previousPoint then
                    local jump = (rawPoint - previousPoint).Magnitude
                    if jump <= 280 then
                        local elapsed = math.clamp(now - (entry.tracerLastUpdate or now), 0, 0.25)
                        local alpha = 1 - math.exp(-smoothingRate * elapsed)
                        endPoint = previousPoint:Lerp(rawPoint, alpha)
                    end
                end
                entry.tracerScreenPosition = endPoint
                entry.tracerLastUpdate = now

                local delta2D = endPoint - startPoint
                local length = delta2D.Magnitude
                if length > 1 then
                    local angle = math.deg(math.atan2(delta2D.Y, delta2D.X))
                    local midpoint = (startPoint + endPoint) * 0.5
                    local position = UDim2.fromOffset(midpoint.X, midpoint.Y)
                    entry.tracerGlow.Position = position
                    entry.tracerGlow.Size = UDim2.fromOffset(length, lineThickness + 4)
                    entry.tracerGlow.Rotation = angle
                    local fade = 1
                    if uiSettings.tracerDistanceFade and rootPosition then
                        local distanceRatio = math.sqrt(candidate.distanceSquared) / math.max(1, tracerRange)
                        fade = 1 - math.clamp((distanceRatio - uiSettings.tracerFadeStart) / math.max(0.01, uiSettings.tracerFadeEnd - uiSettings.tracerFadeStart), 0, 1)
                    end
                    entry.tracerLine.BackgroundTransparency = math.clamp(uiSettings.tracerLineTransparency + (1 - fade), 0, 1)
                    entry.tracerGlow.BackgroundTransparency = math.clamp(uiSettings.tracerGlowTransparency + (1 - fade), 0, 1)
                    if uiSettings.tracerPulse and not reduced then
                        entry.tracerDot.BackgroundTransparency = 0.05 + (0.35 * (0.5 + 0.5 * math.sin(now * 4)))
                    else
                        entry.tracerDot.BackgroundTransparency = 0.05
                    end
                    entry.tracerLine.Position = position
                    entry.tracerLine.Size = UDim2.fromOffset(length, lineThickness)
                    entry.tracerLine.Rotation = angle
                    entry.tracerDot.Position = UDim2.fromOffset(endPoint.X, endPoint.Y)
                    entry.tracerGlow.Visible = true
                    entry.tracerLine.Visible = true
                    entry.tracerDot.Visible = true
                else
                    hideTracer(entry)
                end
            end
        else
            hideTracer(entry)
        end
    end
    UI.activeTracerCount = limit
end

local function stopTracerUpdater()
    tracerGeneration += 1
    for _, entry in pairs(tracked) do
        hideTracer(entry)
    end
end

local function startTracerUpdater()
    tracerGeneration += 1
    local thisGeneration = tracerGeneration
    if not tracerEnabled or not espEnabled then
        return
    end
    task.spawn(function()
        while running and espEnabled and tracerEnabled and thisGeneration == tracerGeneration do
            updateTracers()
            task.wait(1 / math.clamp(TRACER_FPS, 8, 30))
        end
    end)
end

local function handleDescendantAdded(instance)
    if not running then
        return
    end
    if registerMapCandidate(instance) then
        queueMapThemeRefresh()
    end

    -- Cache bait candidates independently of the toggle so enabling Bait ESP
    -- later does not require a second full Workspace traversal.
    local baitTarget = instance
    if instance:IsA("BasePart") then
        baitTarget = getBaitModelAncestor(instance) or instance
    elseif instance:IsA("StringValue") then
        local isBaitMetadata = table.find(BAIT_ATTRIBUTE_KEYS, instance.Name) ~= nil
        if isBaitMetadata then
            local parent = instance.Parent
            while parent and parent ~= Workspace do
                if parent:IsA("Model") then
                    baitTarget = parent
                    break
                end
                parent = parent.Parent
            end
        end
    end
    if baitTarget:IsA("Model") or baitTarget:IsA("BasePart") then
        local baitType = resolveBaitType(baitTarget)
        if baitType then
            knownBaitCandidates[baitTarget] = baitType
            if baitEspEnabled then addBaitESP(baitTarget) end
        end
    end

    local target = instance
    if instance:IsA("StringValue") or instance:IsA("TextLabel") then
        local metadataName = false
        for _, key in ipairs(SPECIES_ATTRIBUTE_KEYS) do
            if instance.Name == key then
                metadataName = true
                break
            end
        end
        if not metadataName then
            return
        end
        local parent = instance.Parent
        while parent and parent ~= Workspace do
            if parent:IsA("Model") then
                target = parent
                break
            end
            parent = parent.Parent
        end
        if target == instance then
            return
        end
    elseif instance:IsA("BasePart") then
        target = getFishModelAncestor(instance) or instance
    elseif not instance:IsA("Model") then
        return
    end

    local speciesName = resolveFishSpecies(target)
    if speciesName then
        knownFishCandidates[target] = speciesName
        if espEnabled and addESP(target) then
            updateStatus()
        end
    end
end

local function handleDescendantRemoving(instance)
    if unregisterMapCandidate(instance) then
        queueMapThemeRefresh()
    end

    knownFishCandidates[instance] = nil
    knownBaitCandidates[instance] = nil
    if not UI.candidatePruneQueued then
        UI.candidatePruneQueued = true
        task.delay(0.6, function()
            UI.candidatePruneQueued = false
            if not running then return end
            for candidate in pairs(knownFishCandidates) do
                if not candidate.Parent then knownFishCandidates[candidate] = nil end
            end
            for candidate in pairs(knownBaitCandidates) do
                if not candidate.Parent then knownBaitCandidates[candidate] = nil end
            end
        end)
    end

    -- Bait ESP cleanup first; fish ESP cleanup continues independently below.
    local directBait = trackedBaits[instance] or trackedBaitsByAdornee[instance]
    if directBait then
        clearBaitESP(directBait)
    end

    -- Fast path: fish model or its chosen adornee was removed.
    local direct = tracked[instance] or trackedByAdornee[instance]
    if direct then
        clearESP(direct)
        updateStatus()
        return
    end

    -- DescendantRemoving is delivered for each removed descendant, so the old
    -- per-container full-table scans over every candidate were redundant work.
    -- This only sweeps tracked entries whose references actually went stale.
    if instance:IsA("Model") or instance:IsA("Folder") then
        local toClear = {}
        for fishInstance, entry in pairs(tracked) do
            if not fishInstance.Parent or not entry.adornee or not entry.adornee.Parent then
                toClear[#toClear + 1] = fishInstance
            end
        end
        for _, fishInstance in ipairs(toClear) do
            clearESP(fishInstance)
        end
        local baitToClear = {}
        for baitInstance, entry in pairs(trackedBaits) do
            if not baitInstance.Parent or not entry.adornee or not entry.adornee.Parent then
                baitToClear[#baitToClear + 1] = baitInstance
            end
        end
        for _, baitInstance in ipairs(baitToClear) do
            clearBaitESP(baitInstance)
        end
        if #toClear > 0 or #baitToClear > 0 then
            updateStatus()
        end
    end
end

local function disconnectWorkspaceEvents()
    for _, connection in ipairs(workspaceConnections) do
        pcall(function() connection:Disconnect() end)
    end
    table.clear(workspaceConnections)
end

local function connectWorkspaceEvents()
    disconnectWorkspaceEvents()
    workspaceConnections[#workspaceConnections + 1] = Workspace.DescendantAdded:Connect(handleDescendantAdded)
    workspaceConnections[#workspaceConnections + 1] = Workspace.DescendantRemoving:Connect(handleDescendantRemoving)
end

local function startDistanceUpdater()
    updaterGeneration = updaterGeneration + 1
    local thisGeneration = updaterGeneration

    task.spawn(function()
        while running and (espEnabled or baitEspEnabled) and thisGeneration == updaterGeneration do
            if espEnabled then
                updateDistances()
            end
            if baitEspEnabled then
                updateBaitDistances()
            end
            local objectCount = trackedCount + trackedBaitCount
            local configuredDelay = uiSettings.distanceUpdateInterval or DISTANCE_UPDATE_INTERVAL
            if uiSettings.performanceSafeMode then configuredDelay = math.max(configuredDelay, 3.0) end
            local updateDelay = objectCount > 180 and math.max(configuredDelay, 4.0)
                or (objectCount > 90 and math.max(configuredDelay, 3.0) or configuredDelay)
            task.wait(updateDelay)
        end
    end)
end

-- UI helpers -----------------------------------------------------------------
-- All interface colors are normalized to neutral grayscale. ESP highlights and
-- tracer colors live in their own overlay and intentionally keep their map colors.
UI.graniteColor = function(color)
    if typeof(color) ~= "Color3" then
        return color
    end
    local _, _, value = color:ToHSV()
    local level = math.clamp(value, 0, 1)
    return Color3.new(level, level, level)
end

UI.graniteColorSequence = function(sequence)
    if typeof(sequence) ~= "ColorSequence" then
        return sequence
    end
    local keypoints = {}
    for _, point in ipairs(sequence.Keypoints) do
        keypoints[#keypoints + 1] = ColorSequenceKeypoint.new(point.Time, UI.graniteColor(point.Value))
    end
    return ColorSequence.new(keypoints)
end

UI.normalizeGuiProperties = function(className, properties)
    for key, value in pairs(properties) do
        if key == "Color" then
            if typeof(value) == "Color3" then
                properties[key] = UI.graniteColor(value)
            elseif typeof(value) == "ColorSequence" then
                properties[key] = UI.graniteColorSequence(value)
            end
        elseif key == "BackgroundColor3" or key == "TextColor3"
            or key == "BorderColor3" or key == "ImageColor3"
            or key == "ScrollBarImageColor3" then
            properties[key] = UI.graniteColor(value)
        end
    end
    return properties
end

UI.make = function(className, properties, parent)
    local object = Instance.new(className)
    UI.normalizeGuiProperties(className, properties)
    for key, value in pairs(properties) do
        object[key] = value
    end
    object.Parent = parent
    return object
end

UI.tween = function(object, duration, properties)
    UI.normalizeGuiProperties(object.ClassName, properties)
    local requestedDuration = duration or 0.22
    if uiSettings.animationsEnabled == false
        or (uiSettings.hoverEffects == false and requestedDuration <= 0.15) then
        for property, value in pairs(properties) do
            pcall(function() object[property] = value end)
        end
        return nil
    end
    local animation = TweenService:Create(
        object,
        TweenInfo.new(requestedDuration * (uiSettings.animationSpeed or 1), Enum.EasingStyle.Quint, Enum.EasingDirection.Out),
        properties
    )
    animation:Play()
    return animation
end

UI.applyGraniteSkin = function()
    if not gui then return end
    for _, object in ipairs(gui:GetDescendants()) do
        if object:IsA("GuiObject") then
            object.BackgroundColor3 = UI.graniteColor(object.BackgroundColor3)
        end
        if object:IsA("TextLabel") or object:IsA("TextButton") or object:IsA("TextBox") then
            object.TextColor3 = UI.graniteColor(object.TextColor3)
        end
        if object:IsA("ImageLabel") or object:IsA("ImageButton") then
            object.ImageColor3 = UI.graniteColor(object.ImageColor3)
        end
        if object:IsA("ScrollingFrame") then
            object.ScrollBarImageColor3 = UI.graniteColor(object.ScrollBarImageColor3)
        elseif object:IsA("UIStroke") then
            object.Color = UI.graniteColor(object.Color)
        elseif object:IsA("UIGradient") then
            object.Color = UI.graniteColorSequence(object.Color)
        end
    end
end

UI.getGuiParent = function()
    if type(gethui) == "function" then
        local ok, result = pcall(gethui)
        if ok and result then
            return result
        end
    end
    local playerGui = LocalPlayer:FindFirstChildOfClass("PlayerGui")
    if playerGui then
        return playerGui
    end
    return game:GetService("CoreGui")
end

-- Dark glass HUD inspired by the supplied reference. The fishing/ESP logic is
-- kept separate from this UI so each control only changes its own setting.
UI.C = {
    -- Dark granite surfaces, charcoal rows, white typography and silver selection states.
    panel = Color3.fromRGB(22, 23, 25),
    panel2 = Color3.fromRGB(32, 34, 37),
    sidebar = Color3.fromRGB(15, 16, 18),
    row = Color3.fromRGB(45, 47, 51),
    rowHover = Color3.fromRGB(68, 71, 76),
    teal = Color3.fromRGB(190, 194, 200),
    seafoam = Color3.fromRGB(246, 247, 249),
    coral = Color3.fromRGB(210, 213, 218),
    sand = Color3.fromRGB(246, 247, 249),
    muted = Color3.fromRGB(160, 164, 170),
    green = Color3.fromRGB(214, 217, 221),
    red = Color3.fromRGB(124, 128, 134),
}

-- Duplicate-instance prevention: remove an orphaned panel from an earlier run
-- that did not register an Unload handle.
do
    local parent = UI.getGuiParent()
    for _, instanceName in ipairs({"ReelPanelHub", "ReelPanelTracers"}) do
        local existing = parent:FindFirstChild(instanceName)
        if existing then
            pcall(function() existing:Destroy() end)
        end
    end
end
-- NOTE: no `local` here. A shadowed local previously hid this value from
-- UI.applyGraniteSkin, which silently skipped the whole skin pass.
gui = UI.make("ScreenGui", {
    Name = "ReelPanelHub",
    ResetOnSpawn = false,
    IgnoreGuiInset = true,
    ZIndexBehavior = Enum.ZIndexBehavior.Sibling,
}, UI.getGuiParent())
gui.DisplayOrder = 1001
tracerGui = UI.make("ScreenGui", {
    Name = "ReelPanelTracers",
    ResetOnSpawn = false,
    IgnoreGuiInset = true,
    ZIndexBehavior = Enum.ZIndexBehavior.Sibling,
    DisplayOrder = 1000,
}, UI.getGuiParent())
tracerLayer = UI.make("Frame", {
    Name = "TracerLayer",
    Position = UDim2.fromScale(0, 0),
    Size = UDim2.fromScale(1, 1),
    BackgroundTransparency = 1,
    BorderSizePixel = 0,
    Active = false,
}, tracerGui)

UI.initialCamera = Workspace.CurrentCamera
UI.initialViewport = UI.initialCamera and UI.initialCamera.ViewportSize or Vector2.new(1280, 720)
UI.main = UI.make("Frame", {
    Name = "Main",
    AnchorPoint = Vector2.new(0, 0),
    Position = UDim2.fromOffset(
        math.max(20, (UI.initialViewport.X - 700) * 0.5),
        math.max(20, (UI.initialViewport.Y - 620) * 0.5)
    ),
    Size = UDim2.fromOffset(700, 620),
    BackgroundColor3 = UI.C.panel,
    BackgroundTransparency = uiSettings.panelTransparency,
    BorderSizePixel = 0,
    ClipsDescendants = true,
}, gui)
UI.mainScale = UI.make("UIScale", { Scale = 1 }, UI.main)
UI.mainCorner = UI.make("UICorner", { CornerRadius = UDim.new(0, uiSettings.cornerRadius) }, UI.main)
UI.mainGraniteGradient = UI.make("UIGradient", {
    Color = ColorSequence.new({
        ColorSequenceKeypoint.new(0, Color3.fromRGB(27, 28, 31)),
        ColorSequenceKeypoint.new(0.55, Color3.fromRGB(35, 37, 41)),
        ColorSequenceKeypoint.new(1, Color3.fromRGB(22, 23, 26)),
    }),
    Rotation = 32,
}, UI.main)
UI.mainStroke = UI.make("UIStroke", { Color = Color3.fromRGB(145, 149, 155), Transparency = 0.48, Thickness = 1 }, UI.main)
UI.applyResponsiveScale = function()
    local camera = Workspace.CurrentCamera
    local viewport = camera and camera.ViewportSize or UI.initialViewport
    local availableWidth = math.max(280, viewport.X - 24)
    local availableHeight = math.max(250, viewport.Y - 24)
    local scale = math.clamp(math.min(1, availableWidth / 700, availableHeight / 620), 0.35, 1)
    UI.mainScale.Scale = scale
    local scaledWidth = 700 * scale
    local scaledHeight = 620 * scale
    local maxX = math.max(12, viewport.X - scaledWidth - 12)
    local maxY = math.max(12, viewport.Y - scaledHeight - 12)
    UI.main.Position = UDim2.fromOffset(
        math.clamp(UI.main.Position.X.Offset, 12, maxX),
        math.clamp(UI.main.Position.Y.Offset, 12, maxY)
    )
end
UI.applyResponsiveScale()
UI.viewportConnection = nil
UI.bindViewportCamera = function(camera)
    if UI.viewportConnection then
        pcall(function() UI.viewportConnection:Disconnect() end)
    end
    UI.viewportConnection = nil
    if camera then
        UI.viewportConnection = camera:GetPropertyChangedSignal("ViewportSize"):Connect(UI.applyResponsiveScale)
        table.insert(connections, UI.viewportConnection)
    end
    UI.applyResponsiveScale()
end
UI.bindViewportCamera(Workspace.CurrentCamera)
table.insert(connections, Workspace:GetPropertyChangedSignal("CurrentCamera"):Connect(function()
    UI.bindViewportCamera(Workspace.CurrentCamera)
end))

UI.header = UI.make("Frame", {
    Name = "Header",
    Size = UDim2.new(1, 0, 0, 42),
    BackgroundColor3 = Color3.fromRGB(42, 44, 48),
    BorderSizePixel = 0,
    Active = true,
}, UI.main)
UI.headerGradient = UI.make("UIGradient", {
    Color = ColorSequence.new({
        ColorSequenceKeypoint.new(0, Color3.fromRGB(74, 77, 83)),
        ColorSequenceKeypoint.new(1, Color3.fromRGB(31, 33, 36)),
    }),
    Rotation = 0,
}, UI.header)

UI.headerTitle = UI.make("TextLabel", {
    Name = "Title",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(13, 0),
    Size = UDim2.new(1, -102, 1, 0),
    Font = Enum.Font.GothamBold,
    Text = "Reel Panel  ·  Dark Granite  ·  v" .. VERSION,
    TextColor3 = UI.C.sand,
    TextSize = 14,
    TextXAlignment = Enum.TextXAlignment.Left,
}, UI.header)

UI.minimizeButton = UI.make("TextButton", {
    Name = "Minimize",
    AnchorPoint = Vector2.new(1, 0.5),
    Position = UDim2.new(1, -42, 0.5, 0),
    Size = UDim2.fromOffset(25, 24),
    BackgroundColor3 = UI.C.row,
    BorderSizePixel = 0,
    Font = Enum.Font.GothamBold,
    Text = "–",
    TextColor3 = UI.C.sand,
    TextSize = 17,
    AutoButtonColor = false,
}, UI.header)
UI.make("UICorner", { CornerRadius = UDim.new(0, 5) }, UI.minimizeButton)

UI.hideButton = UI.make("TextButton", {
    Name = "Hide",
    AnchorPoint = Vector2.new(1, 0.5),
    Position = UDim2.new(1, -10, 0.5, 0),
    Size = UDim2.fromOffset(25, 24),
    BackgroundColor3 = UI.C.row,
    BorderSizePixel = 0,
    Font = Enum.Font.GothamBold,
    Text = "×",
    TextColor3 = UI.C.sand,
    TextSize = 15,
    AutoButtonColor = false,
}, UI.header)
UI.make("UICorner", { CornerRadius = UDim.new(0, 5) }, UI.hideButton)

UI.body = UI.make("Frame", {
    Name = "Body",
    Position = UDim2.fromOffset(0, 42),
    Size = UDim2.new(1, 0, 1, -42),
    BackgroundTransparency = 1,
    BorderSizePixel = 0,
}, UI.main)

UI.sidebar = UI.make("Frame", {
    Name = "Sidebar",
    Position = UDim2.fromOffset(0, 0),
    Size = UDim2.new(0, 138, 1, 0),
    BackgroundColor3 = UI.C.sidebar,
    BackgroundTransparency = 0.08,
    BorderSizePixel = 0,
}, UI.body)
UI.make("TextLabel", {
    Name = "SideCaption",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(12, 10),
    Size = UDim2.new(1, -24, 0, 18),
    Font = Enum.Font.GothamBold,
    Text = "REEL PANEL",
    TextColor3 = UI.C.muted,
    TextSize = 9,
    TextXAlignment = Enum.TextXAlignment.Left,
}, UI.sidebar)

UI.navHolder = UI.make("Frame", {
    Name = "Navigation",
    Position = UDim2.fromOffset(7, 37),
    Size = UDim2.new(1, -14, 1, -79),
    BackgroundTransparency = 1,
}, UI.sidebar)
UI.make("UIListLayout", {
    Padding = UDim.new(0, 5),
    SortOrder = Enum.SortOrder.LayoutOrder,
}, UI.navHolder)

UI.contentHost = UI.make("Frame", {
    Name = "ContentHost",
    Position = UDim2.fromOffset(146, 8),
    Size = UDim2.new(1, -154, 1, -16),
    BackgroundColor3 = Color3.fromRGB(34, 36, 40),
    BackgroundTransparency = 0.12,
    BorderSizePixel = 0,
    ClipsDescendants = true,
}, UI.body)
UI.make("UICorner", { CornerRadius = UDim.new(0, 7) }, UI.contentHost)
UI.make("UIStroke", { Color = Color3.fromRGB(116, 120, 126), Transparency = 0.72, Thickness = 1 }, UI.contentHost)

UI.unloadButton = UI.make("TextButton", {
    Name = "UnloadButton",
    Position = UDim2.new(0, 8, 1, -34),
    Size = UDim2.new(1, -16, 0, 26),
    BackgroundColor3 = UI.C.row,
    BorderSizePixel = 0,
    AutoButtonColor = false,
    Font = Enum.Font.GothamSemibold,
    Text = "UNLOAD",
    TextColor3 = UI.C.muted,
    TextSize = 10,
}, UI.sidebar)
UI.make("UICorner", { CornerRadius = UDim.new(0, 5) }, UI.unloadButton)

UI.pages = {}
UI.navButtons = {}
UI.currentPage = nil
UI.newPage = function(name)
    local page = UI.make("Frame", {
        Name = name,
        Position = UDim2.fromOffset(0, 0),
        Size = UDim2.fromScale(1, 1),
        BackgroundTransparency = 1,
        BorderSizePixel = 0,
        Visible = false,
    }, UI.contentHost)
    UI.pages[name] = page
    return page
end

UI.overviewPage = UI.newPage("Overview")
UI.filterPanel = UI.newPage("FishFilters")
UI.baitPage = UI.newPage("BaitESP")
UI.visualPage = UI.newPage("Visuals")
UI.settingsPage = UI.newPage("Settings")
UI.diagPage = UI.newPage("Diagnostics")

UI.makePageTitle = function(parent, text)
    return UI.make("TextLabel", {
        BackgroundTransparency = 1,
        Position = UDim2.fromOffset(13, 10),
        Size = UDim2.new(1, -26, 0, 26),
        Font = Enum.Font.GothamBold,
        Text = text,
        TextColor3 = UI.C.sand,
        TextSize = 16,
        TextXAlignment = Enum.TextXAlignment.Left,
    }, parent)
end

UI.makeRowButton = function(parent, name, text, y, height)
    local button = UI.make("TextButton", {
        Name = name,
        Position = UDim2.fromOffset(12, y),
        Size = UDim2.new(1, -24, 0, height or 38),
        BackgroundColor3 = UI.C.row,
        BorderSizePixel = 0,
        AutoButtonColor = false,
        Font = Enum.Font.GothamSemibold,
        Text = text,
        TextColor3 = UI.C.sand,
        TextSize = 12,
    }, parent)
    UI.make("UICorner", { CornerRadius = UDim.new(0, 6) }, button)
    table.insert(connections, button.MouseEnter:Connect(function()
        UI.tween(button, 0.13, { BackgroundColor3 = UI.C.rowHover })
    end))
    table.insert(connections, button.MouseLeave:Connect(function()
        UI.tween(button, 0.13, { BackgroundColor3 = UI.C.row })
    end))
    return button
end

UI.makeToggle = function(parent, name, text, x, y, width, initial, height)
    local button = UI.makeRowButton(parent, name, text, y, height or 29)
    button.Position = UDim2.fromOffset(x, y)
    button.Size = UDim2.fromOffset(width, height or 29)
    button.TextSize = 9
    button:SetAttribute("VisualEnabled", initial == true)
    button.BackgroundColor3 = initial and UI.C.teal or UI.C.row
    button.TextColor3 = initial and UI.C.panel or UI.C.sand
    table.insert(connections, button.MouseEnter:Connect(function()
        local active = button:GetAttribute("VisualEnabled") == true
        UI.tween(button, 0.13, { BackgroundColor3 = active and UI.C.teal or UI.C.rowHover })
    end))
    table.insert(connections, button.MouseLeave:Connect(function()
        local active = button:GetAttribute("VisualEnabled") == true
        UI.tween(button, 0.13, { BackgroundColor3 = active and UI.C.teal or UI.C.row })
    end))
    return button
end

UI.addNav = function(name, label, order)
    local button = UI.make("TextButton", {
        Name = "Nav_" .. name,
        Size = UDim2.new(1, 0, 0, 32),
        BackgroundColor3 = UI.C.sidebar,
        BorderSizePixel = 0,
        AutoButtonColor = false,
        Font = Enum.Font.Gotham,
        Text = "  " .. label,
        TextColor3 = UI.C.muted,
        TextSize = 11,
        TextXAlignment = Enum.TextXAlignment.Left,
        LayoutOrder = order,
    }, UI.navHolder)
    UI.make("UICorner", { CornerRadius = UDim.new(0, 5) }, button)
    UI.navButtons[name] = button
    table.insert(connections, button.MouseEnter:Connect(function()
        if UI.currentPage ~= name then
            UI.tween(button, 0.12, { BackgroundColor3 = UI.C.rowHover })
        end
    end))
    table.insert(connections, button.MouseLeave:Connect(function()
        if UI.currentPage ~= name then
            UI.tween(button, 0.12, { BackgroundColor3 = UI.C.sidebar })
        end
    end))
    return button
end

UI.showPage = function(name)
    local page = UI.pages[name]
    if not page or UI.currentPage == name then
        return
    end
    for pageName, oldPage in pairs(UI.pages) do
        if oldPage.Visible then
            UI.tween(oldPage, uiSettings.pageTransition, { Position = UDim2.fromOffset(0, -8) })
            task.delay(uiSettings.pageTransition * (uiSettings.animationSpeed or 1) + 0.02, function()
                if oldPage.Parent and UI.currentPage ~= pageName then
                    oldPage.Visible = false
                end
            end)
        end
    end
    UI.currentPage = name
    page.Visible = true
    page.Position = UDim2.fromOffset(0, 10)
    UI.tween(page, uiSettings.pageTransition, { Position = UDim2.fromOffset(0, 0) })
    for pageName, button in pairs(UI.navButtons) do
        UI.tween(button, 0.15, {
            BackgroundColor3 = pageName == name and UI.C.rowHover or UI.C.sidebar,
            TextColor3 = pageName == name and UI.C.seafoam or UI.C.muted,
        })
    end
end

UI.addNav("Overview", "Tab Overview", 1)
UI.addNav("FishFilters", "Tab Fish Filters", 2)
UI.addNav("BaitESP", "Tab Bait ESP", 3)
UI.addNav("Visuals", "Tab Visuals", 4)
UI.addNav("Settings", "Tab Settings", 5)
UI.addNav("Diagnostics", "Tab Diagnostics", 6)
for name, button in pairs(UI.navButtons) do
    local pageName = name
    table.insert(connections, button.Activated:Connect(function()
        UI.showPage(pageName)
    end))
end

-- Overview page --------------------------------------------------------------
UI.makePageTitle(UI.overviewPage, "Fish ESP")
status = UI.make("TextLabel", {
    Name = "Status",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(14, 48),
    Size = UDim2.new(1, -28, 0, 38),
    Font = Enum.Font.Gotham,
    Text = string.format("ESP is off. %d fish species available.", #SPECIES_NAMES),
    TextColor3 = UI.C.muted,
    TextSize = 11,
    TextWrapped = true,
    TextXAlignment = Enum.TextXAlignment.Left,
}, UI.overviewPage)

UI.espButton = UI.makeRowButton(UI.overviewPage, "FishESPButton", "FISH ESP: OFF", 96, 42)
UI.espButton.BackgroundColor3 = UI.C.rowHover
UI.espButton.TextColor3 = UI.C.seafoam
UI.make("TextLabel", {
    Name = "OverviewHint",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(15, 149),
    Size = UDim2.new(1, -30, 0, 54),
    Font = Enum.Font.Gotham,
    Text = "Known species are grouped by map. A fish observed in both maps appears in both regional filters.",
    TextColor3 = UI.C.muted,
    TextSize = 11,
    TextWrapped = true,
    TextXAlignment = Enum.TextXAlignment.Left,
    TextYAlignment = Enum.TextYAlignment.Top,
}, UI.overviewPage)
UI.mapStatus = UI.make("TextLabel", {
    Name = "MapDetectionStatus", BackgroundTransparency = 1,
    Position = UDim2.fromOffset(15, 211), Size = UDim2.new(1, -30, 0, 20),
    Font = Enum.Font.GothamSemibold, Text = "Detected map: scanning...",
    TextColor3 = UI.C.muted, TextSize = 10, TextXAlignment = Enum.TextXAlignment.Left,
}, UI.overviewPage)
UI.mapRefreshButton = UI.makeRowButton(UI.overviewPage, "MapRefresh", "REFRESH MAP DETECTION", 238, 30)
UI.mapRefreshButton.Position = UDim2.fromOffset(14, 238)
UI.mapRefreshButton.Size = UDim2.new(1, -28, 0, 30)
table.insert(connections, UI.mapRefreshButton.Activated:Connect(function()
    if not uiSettings.mapRefreshButton then return end
    UI.mapStatus.Text = "Map detection: rescanning Workspace..."
    task.spawn(function()
        if UI.scanMapCandidatesOnce then
            UI.scanMapCandidatesOnce(true)
        else
            local detected, source = detectActiveMapThemeWithSource()
            if running then applyMapTheme(detected, source) end
        end
        if uiSettings.mapRescanOnRefresh then
            task.delay(0.25, function()
                if not running then return end
                for instance, speciesName in pairs(knownFishCandidates) do
                    if instance and instance.Parent then rememberSpeciesRegion(instance, speciesName, true) end
                end
                if UI.updateFishRegionUI then UI.updateFishRegionUI() end
            end)
        end
    end)
end))

UI.mapOverrideButton = UI.makeRowButton(UI.overviewPage, "MapOverride", "MAP FILTER: AUTO  ·  CLICK TO CYCLE", 274, 28)
UI.mapOverrideButton.Position = UDim2.fromOffset(14, 274)
UI.mapOverrideButton.Size = UDim2.new(0.5, -20, 0, 28)
UI.mapOverrideButton.TextSize = 9
UI.rescanButton = UI.makeRowButton(UI.overviewPage, "RescanESP", "RESCAN ESP", 274, 28)
UI.rescanButton.Position = UDim2.new(0.5, 6, 0, 274)
UI.rescanButton.Size = UDim2.new(0.5, -20, 0, 28)
UI.rescanButton.TextSize = 9
table.insert(connections, UI.mapOverrideButton.Activated:Connect(function()
    if not running then return end
    local order = { "Auto", "Florida", "Japan" }
    local current = table.find(order, uiSettings.mapRegionOverride) or 1
    uiSettings.mapRegionOverride = order[current % #order + 1]
    UI.applyMapRegionOverride()
    UI.refreshSettingButtons()
    schedulePersistentSave()
end))
table.insert(connections, UI.rescanButton.Activated:Connect(function()
    if not running then return end
    if uiSettings.clearStaleOnRefresh then
        clearAllESP()
        clearAllBaitESP()
    end
    if espEnabled then scanFish() end
    if baitEspEnabled then scanBaits() end
    UI.lastRescanAt = os.clock()
    UI.showStatusToast("ESP RESCAN REQUESTED")
    updateStatus()
    updateBaitStatus()
end))

UI.overviewStats = UI.make("TextLabel", {
    Name = "OverviewStats",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(15, 310),
    Size = UDim2.new(1, -30, 0, 200),
    Font = Enum.Font.Code,
    Text = "",
    TextColor3 = UI.C.muted,
    TextSize = 10,
    TextWrapped = true,
    TextXAlignment = Enum.TextXAlignment.Left,
    TextYAlignment = Enum.TextYAlignment.Top,
}, UI.overviewPage)

UI.updateOverviewStats = function()
    local label = UI.overviewStats
    if not label or not label.Parent then return end
    local lines = {}
    lines[#lines + 1] = string.format("Reel Panel v%s · profile %s", VERSION, PERFORMANCE_PROFILE)
    local theme = UI.detectedMapTheme
    if theme == "Japan" or theme == "Florida" then
        lines[#lines + 1] = string.format("Map: %s (%s) · override %s", theme, tostring(UI.detectedMapSource or "-"), uiSettings.mapRegionOverride)
    else
        lines[#lines + 1] = string.format("Map: unknown · %d hint(s) · override %s", mapCandidateCount, uiSettings.mapRegionOverride)
    end
    lines[#lines + 1] = string.format("Fish ESP: %s · %d tracked (cap %d)", espEnabled and "ON" or "OFF", trackedCount, UI.effectiveFishCap())
    lines[#lines + 1] = string.format("Bait ESP: %s · %d tracked (cap %d)", baitEspEnabled and "ON" or "OFF", trackedBaitCount, UI.effectiveBaitCap())
    if tracerEnabled and espEnabled then
        lines[#lines + 1] = string.format("Tracers: ON · %d drawn (cap %d) · %d FPS", UI.activeTracerCount or 0, UI.computeTracerCap(), TRACER_FPS)
    else
        lines[#lines + 1] = string.format("Tracers: %s", tracerEnabled and "standby" or "OFF")
    end
    lines[#lines + 1] = string.format("Scan batch %d · distance refresh %.2fs", SCAN_BATCH_SIZE, DISTANCE_UPDATE_INTERVAL)
    if UI.measuredFps then
        lines[#lines + 1] = string.format("Measured client FPS: %d", math.floor(UI.measuredFps + 0.5))
    end
    label.Text = table.concat(lines, "\n")
end

-- Fish filter page ------------------------------------------------------------
UI.makePageTitle(UI.filterPanel, "Fish Filters")
UI.regionCaption = UI.make("TextLabel", {
    Name = "RegionCaption",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(14, 39),
    Size = UDim2.new(1, -28, 0, 15),
    Font = Enum.Font.GothamSemibold,
    Text = "FILTER SPECIES BY MAP",
    TextColor3 = UI.C.muted,
    TextSize = 9,
    TextXAlignment = Enum.TextXAlignment.Left,
}, UI.filterPanel)

UI.regionButtons = {}
UI.setFishRegionFilter = function(region)
    if region ~= "All" and region ~= "Florida" and region ~= "Japan" then
        return
    end
    activeFishRegion = region
    UI.updateFishRegionUI()
    schedulePersistentSave()
end

local regionButtonSpecs = {
    { name = "All", text = "ALL MAPS", x = 12, width = 166 },
    { name = "Florida", text = "FLORIDA", x = 190, width = 166 },
    { name = "Japan", text = "JAPAN", x = 368, width = 166 },
}
for _, spec in ipairs(regionButtonSpecs) do
    local regionName = spec.name
    local button = UI.makeRowButton(UI.filterPanel, "Region_" .. regionName, spec.text, 57, 29)
    button.Position = UDim2.fromOffset(spec.x, 57)
    button.Size = UDim2.fromOffset(spec.width, 29)
    button.TextSize = 10
    UI.regionButtons[regionName] = button
    table.insert(connections, button.Activated:Connect(function()
        UI.setFishRegionFilter(regionName)
    end))
end

UI.fishSearchBox = UI.make("TextBox", {
    Name = "FishSearch", Position = UDim2.fromOffset(12, 88), Size = UDim2.new(1, -74, 0, 27),
    BackgroundColor3 = UI.C.row, BorderSizePixel = 0, ClearTextOnFocus = false,
    Font = Enum.Font.Gotham, Text = "", PlaceholderText = "Search fish...", PlaceholderColor3 = UI.C.muted,
    TextColor3 = UI.C.sand, TextSize = 10, TextXAlignment = Enum.TextXAlignment.Left,
}, UI.filterPanel)
UI.make("UICorner", {CornerRadius=UDim.new(0,5)}, UI.fishSearchBox)
UI.addSpeciesButton = UI.make("TextButton", {
    Name = "AddSpecies",
    AnchorPoint = Vector2.new(1, 0),
    Position = UDim2.new(1, -12, 0, 88),
    Size = UDim2.fromOffset(56, 27),
    BackgroundColor3 = UI.C.row,
    BorderSizePixel = 0,
    AutoButtonColor = false,
    Font = Enum.Font.GothamSemibold,
    Text = "+ ADD",
    TextColor3 = UI.C.sand,
    TextSize = 9,
}, UI.filterPanel)
UI.make("UICorner", { CornerRadius = UDim.new(0, 5) }, UI.addSpeciesButton)
table.insert(connections, UI.addSpeciesButton.Activated:Connect(function()
    local raw = UI.fishSearchBox.Text
    if UI.addCustomSpecies(raw) then
        UI.fishSearchBox.Text = ""
        UI.showStatusToast("SPECIES ADDED  ·  " .. string.upper((raw:gsub("^%s+", ""):gsub("%s+$", ""))))
    end
end))

UI.filterButton = UI.make("TextLabel", {
    Name = "FilterTotal",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(14, 119),
    Size = UDim2.new(1, -28, 0, 16),
    Font = Enum.Font.Gotham,
    Text = "FISH FILTERS",
    TextColor3 = UI.C.muted,
    TextSize = 10,
    TextXAlignment = Enum.TextXAlignment.Left,
}, UI.filterPanel)
UI.filterCount = UI.make("TextLabel", {
    Name = "FilterCount",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(14, 136),
    Size = UDim2.new(1, -28, 0, 14),
    Font = Enum.Font.Gotham,
    Text = "",
    TextColor3 = UI.C.muted,
    TextSize = 9,
    TextXAlignment = Enum.TextXAlignment.Left,
}, UI.filterPanel)

UI.speciesList = UI.make("ScrollingFrame", {
    Name = "SpeciesList",
    Position = UDim2.fromOffset(10, 154),
    Size = UDim2.new(1, -20, 1, -203),
    BackgroundColor3 = Color3.fromRGB(23, 28, 31),
    BackgroundTransparency = 0.06,
    BorderSizePixel = 0,
    ScrollBarThickness = 4,
    ScrollBarImageColor3 = UI.C.teal,
    ScrollingDirection = Enum.ScrollingDirection.Y,
    AutomaticCanvasSize = Enum.AutomaticSize.Y,
    CanvasSize = UDim2.new(0, 0, 0, 0),
}, UI.filterPanel)
UI.make("UICorner", { CornerRadius = UDim.new(0, 6) }, UI.speciesList)
UI.speciesLayout = UI.make("UIListLayout", {
    Padding = UDim.new(0, 3),
    SortOrder = Enum.SortOrder.LayoutOrder,
}, UI.speciesList)
UI.make("UIPadding", {
    PaddingTop = UDim.new(0, 5),
    PaddingBottom = UDim.new(0, 5),
    PaddingLeft = UDim.new(0, 5),
    PaddingRight = UDim.new(0, 5),
}, UI.speciesList)
UI.hiddenSpeciesHolder = UI.make("Frame", {
    Name = "HiddenSpeciesRows",
    Position = UDim2.fromOffset(0, 0),
    Size = UDim2.fromOffset(0, 0),
    BackgroundTransparency = 1,
    Visible = false,
}, UI.filterPanel)

UI.speciesButtons = {}
UI.isSpeciesInRegion = function(speciesName, region)
    if region == "All" then
        return true
    end
    local membership = speciesRegions[speciesName]
    return membership ~= nil and membership[region] == true
end

UI.updateFilterCounts = function()
    local enabledCount = 0
    local visibleCount = 0
    for _, speciesName in ipairs(SPECIES_NAMES) do
        if UI.isSpeciesInRegion(speciesName, activeFishRegion) then
            visibleCount += 1
            if selectedSpecies[speciesName] then
                enabledCount += 1
            end
        end
    end
    local regionLabel = activeFishRegion == "All" and "ALL MAPS" or string.upper(activeFishRegion)
    UI.filterButton.Text = string.format("%s FISH  ·  %d/%d ENABLED", regionLabel, enabledCount, visibleCount)
    UI.filterCount.Text = string.format("%d species listed in this filter · fish observed in both maps appear in both", visibleCount)
end

UI.updateFilterUI = function()
    for _, speciesName in ipairs(SPECIES_NAMES) do
        local button = UI.speciesButtons[speciesName]
        if button then
            local visible = UI.isSpeciesInRegion(speciesName, activeFishRegion)
            local searchText = string.lower((UI.fishSearchBox and UI.fishSearchBox.Text) or "")
            if uiSettings.fishSearch and searchText ~= "" and not string.find(string.lower(speciesName), searchText, 1, true) then visible = false end
            local isFavorite = uiSettings.favoriteSpecies ~= nil and uiSettings.favoriteSpecies[speciesName] == true
            if uiSettings.favoritesOnly and not isFavorite then visible = false end
            if visible then
                if button.Parent ~= UI.speciesList then
                    button.Parent = UI.speciesList
                end
                button.Visible = true
                local enabled = selectedSpecies[speciesName] == true
                button.Text = (enabled and "●  " or "○  ") .. (isFavorite and "★  " or "") .. speciesName
                UI.tween(button, 0.10, {
                    BackgroundColor3 = enabled and UI.C.rowHover or UI.C.row,
                    TextColor3 = enabled and UI.C.sand or UI.C.muted,
                })
            else
                button.Visible = false
                if button.Parent ~= UI.hiddenSpeciesHolder then
                    button.Parent = UI.hiddenSpeciesHolder
                end
            end
        end
    end
    UI.updateFilterCounts()
end

UI.updateFishRegionUI = function()
    UI.speciesList.CanvasPosition = Vector2.new(0, 0)
    UI.updateFilterUI()
    for regionName, button in pairs(UI.regionButtons) do
        local active = activeFishRegion == regionName
        if uiSettings.mapShowRegionCounts then
            local count = 0
            for _, speciesName in ipairs(SPECIES_NAMES) do
                if UI.isSpeciesInRegion(speciesName, regionName) then count += 1 end
            end
            local label = regionName == "All" and "ALL MAPS" or string.upper(regionName)
            button.Text = string.format("%s  ·  %d", label, count)
        else
            button.Text = regionName == "All" and "ALL MAPS" or string.upper(regionName)
        end
        button.BackgroundColor3 = active and UI.C.teal or UI.C.row
        button.TextColor3 = active and UI.C.panel or UI.C.sand
    end
end

UI.createSpeciesButton = function(speciesName)
    if UI.speciesButtons[speciesName] then
        return
    end
    if not speciesRegions[speciesName] then
        speciesRegions[speciesName] = { Florida = true, Japan = false }
    end
    local order = table.find(SPECIES_NAMES, speciesName) or #SPECIES_NAMES
    local fishName = speciesName
    local speciesButton = UI.make("TextButton", {
        Name = "Species_" .. tostring(order),
        Size = UDim2.new(1, -2, 0, 25),
        BackgroundColor3 = UI.C.rowHover,
        BorderSizePixel = 0,
        AutoButtonColor = false,
        Font = Enum.Font.GothamSemibold,
        Text = "●  " .. fishName,
        TextColor3 = UI.C.sand,
        TextSize = 10,
        TextXAlignment = Enum.TextXAlignment.Left,
        LayoutOrder = order,
    }, UI.speciesList)
    UI.make("UICorner", { CornerRadius = UDim.new(0, 5) }, speciesButton)
    UI.speciesButtons[fishName] = speciesButton
    table.insert(connections, speciesButton.MouseButton2Click:Connect(function()
        if not uiSettings.favoriteQuickFilter then return end
        uiSettings.favoriteSpecies = uiSettings.favoriteSpecies or {}
        uiSettings.favoriteSpecies[fishName] = not uiSettings.favoriteSpecies[fishName]
        schedulePersistentSave()
        UI.updateFilterUI()
    end))
    table.insert(connections, speciesButton.Activated:Connect(function()
        selectedSpecies[fishName] = not selectedSpecies[fishName]
        schedulePersistentSave()
        if not selectedSpecies[fishName] then
            local toClear = {}
            for instance, entry in pairs(tracked) do
                if entry.species == fishName then
                    toClear[#toClear + 1] = instance
                end
            end
            for _, instance in ipairs(toClear) do
                clearESP(instance)
            end
            updateStatus()
        elseif espEnabled then
            scanFish()
        end
        UI.updateFilterUI()
    end))
end

for _, speciesName in ipairs(SPECIES_NAMES) do
    UI.createSpeciesButton(speciesName)
end

UI.allOnButton = UI.makeRowButton(UI.filterPanel, "AllOnButton", "SELECT ALL", 0, 28)
UI.allOnButton.Position = UDim2.new(0, 10, 1, -38)
UI.allOnButton.Size = UDim2.new(0.5, -15, 0, 28)
UI.allOffButton = UI.makeRowButton(UI.filterPanel, "AllOffButton", "CLEAR", 0, 28)
UI.allOffButton.Position = UDim2.new(0.5, 5, 1, -38)
UI.allOffButton.Size = UDim2.new(0.5, -15, 0, 28)
UI.allOffButton.BackgroundColor3 = UI.C.row

UI.setAllSpecies = function(enabled)
    for _, speciesName in ipairs(SPECIES_NAMES) do
        if UI.isSpeciesInRegion(speciesName, activeFishRegion) then
            selectedSpecies[speciesName] = enabled
        end
    end
    schedulePersistentSave()
    if enabled and espEnabled then
        scanFish()
    elseif not enabled then
        local toClear = {}
        for instance, entry in pairs(tracked) do
            if UI.isSpeciesInRegion(entry.species, activeFishRegion) then
                toClear[#toClear + 1] = instance
            end
        end
        for _, instance in ipairs(toClear) do
            clearESP(instance)
        end
        updateStatus()
    end
    UI.updateFilterUI()
end

table.insert(connections, UI.allOnButton.Activated:Connect(function()
    UI.setAllSpecies(true)
end))
table.insert(connections, UI.allOffButton.Activated:Connect(function()
    UI.setAllSpecies(false)
end))
UI.updateFishRegionUI()
table.insert(connections, UI.fishSearchBox:GetPropertyChangedSignal("Text"):Connect(function() UI.updateFilterUI() end))

-- Bait ESP page ---------------------------------------------------------------
UI.makePageTitle(UI.baitPage, "Bait ESP")
baitStatus = UI.make("TextLabel", {
    Name = "BaitStatus",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(14, 39),
    Size = UDim2.new(1, -28, 0, 25),
    Font = Enum.Font.Gotham,
    Text = string.format("Bait ESP is off. %d bait types available.", #BAIT_NAMES),
    TextColor3 = UI.C.muted,
    TextSize = 10,
    TextWrapped = true,
    TextXAlignment = Enum.TextXAlignment.Left,
}, UI.baitPage)
UI.baitEspButton = UI.makeRowButton(UI.baitPage, "BaitESPButton", "BAIT ESP: OFF", 68, 38)
UI.baitEspButton.BackgroundColor3 = UI.C.rowHover
UI.baitEspButton.TextColor3 = Color3.fromRGB(221, 255, 246)
UI.make("TextLabel", {
    Name = "BaitHint",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(15, 111),
    Size = UDim2.new(1, -30, 0, 31),
    Font = Enum.Font.Gotham,
    Text = "Tracks replicated bait models by name or BaitType/BaitName metadata. 'From Your Bag' is a source, not a world model.",
    TextColor3 = UI.C.muted,
    TextSize = 9,
    TextWrapped = true,
    TextXAlignment = Enum.TextXAlignment.Left,
    TextYAlignment = Enum.TextYAlignment.Top,
}, UI.baitPage)
UI.baitSearchBox = UI.make("TextBox", {
    Name = "BaitSearch", Position = UDim2.fromOffset(10, 146), Size = UDim2.new(1, -20, 0, 26),
    BackgroundColor3 = UI.C.row, BorderSizePixel = 0, ClearTextOnFocus = false,
    Font = Enum.Font.Gotham, Text = "", PlaceholderText = "Search bait...",
    PlaceholderColor3 = UI.C.muted, TextColor3 = UI.C.sand, TextSize = 10,
    TextXAlignment = Enum.TextXAlignment.Left,
}, UI.baitPage)
UI.make("UICorner", {CornerRadius=UDim.new(0,5)}, UI.baitSearchBox)
UI.baitList = UI.make("ScrollingFrame", {
    Name = "BaitFilters",
    Position = UDim2.fromOffset(10, 178),
    Size = UDim2.new(1, -20, 1, -256),
    BackgroundColor3 = Color3.fromRGB(23, 28, 31),
    BackgroundTransparency = 0.06,
    BorderSizePixel = 0,
    ScrollBarThickness = 4,
    ScrollBarImageColor3 = UI.C.teal,
    ScrollingDirection = Enum.ScrollingDirection.Y,
    AutomaticCanvasSize = Enum.AutomaticSize.Y,
    CanvasSize = UDim2.new(0, 0, 0, 0),
}, UI.baitPage)
UI.make("UICorner", { CornerRadius = UDim.new(0, 6) }, UI.baitList)
UI.make("UIListLayout", {
    Padding = UDim.new(0, 3),
    SortOrder = Enum.SortOrder.LayoutOrder,
}, UI.baitList)
UI.make("UIPadding", {
    PaddingTop = UDim.new(0, 5),
    PaddingBottom = UDim.new(0, 5),
    PaddingLeft = UDim.new(0, 5),
    PaddingRight = UDim.new(0, 5),
}, UI.baitList)

UI.baitButtons = {}
updateBaitStatus = function()
    if baitStatus and baitStatus.Parent then
        if baitEspEnabled then
            if uiSettings.showBaitCountStatus ~= false then
                baitStatus.Text = string.format("Bait ESP active. Tracking %d bait objects.", trackedBaitCount)
            else
                baitStatus.Text = "Bait ESP active."
            end
        else
            baitStatus.Text = string.format("Bait ESP is off. %d bait types available.", #BAIT_NAMES)
        end
    end
    if UI.updateOverviewStats then UI.updateOverviewStats() end
end

UI.updateBaitFilters = function()
    for _, baitName in ipairs(BAIT_NAMES) do
        local button = UI.baitButtons[baitName]
        if button then
            local enabled = selectedBaits[baitName] == true
            local query = string.lower((UI.baitSearchBox and UI.baitSearchBox.Text) or "")
            local matchesSearch = not uiSettings.baitSearch or query == "" or string.find(string.lower(tostring(baitName)), query, 1, true) ~= nil
            local matchesSelection = not uiSettings.baitSelectedOnly or enabled
            button.Visible = matchesSearch and matchesSelection
            button.Text = (enabled and "●  " or "○  ") .. baitName
            UI.tween(button, 0.12, {
                BackgroundColor3 = enabled and UI.C.rowHover or UI.C.row,
                TextColor3 = enabled and UI.C.sand or UI.C.muted,
            })
        end
    end
end

for index, baitName in ipairs(BAIT_NAMES) do
    local selectedName = baitName
    local button = UI.make("TextButton", {
        Name = "Bait_" .. tostring(index),
        Size = UDim2.new(1, -2, 0, 26),
        BackgroundColor3 = selectedBaits[selectedName] and UI.C.rowHover or UI.C.row,
        BorderSizePixel = 0,
        AutoButtonColor = false,
        Font = Enum.Font.GothamSemibold,
        Text = (selectedBaits[selectedName] and "●  " or "○  ") .. selectedName,
        TextColor3 = selectedBaits[selectedName] and UI.C.sand or UI.C.muted,
        TextSize = 10,
        TextXAlignment = Enum.TextXAlignment.Left,
        LayoutOrder = index,
    }, UI.baitList)
    UI.make("UICorner", { CornerRadius = UDim.new(0, 5) }, button)
    UI.baitButtons[selectedName] = button
    table.insert(connections, button.Activated:Connect(function()
        selectedBaits[selectedName] = not selectedBaits[selectedName]
        schedulePersistentSave()
        if not selectedBaits[selectedName] then
            local toClear = {}
            for instance, entry in pairs(trackedBaits) do
                if entry.baitType == selectedName then
                    toClear[#toClear + 1] = instance
                end
            end
            for _, instance in ipairs(toClear) do
                clearBaitESP(instance)
            end
            updateBaitStatus()
        elseif baitEspEnabled then
            scanBaits()
        end
        UI.updateBaitFilters()
    end))
end

UI.baitShowAllButton = UI.makeRowButton(UI.baitPage, "BaitShowAll", "SHOW ALL", 0, 28)
UI.baitShowAllButton.Position = UDim2.new(0, 10, 1, -36)
UI.baitShowAllButton.Size = UDim2.new(0.5, -15, 0, 27)
UI.baitClearButton = UI.makeRowButton(UI.baitPage, "BaitClear", "CLEAR", 0, 28)
UI.baitClearButton.Position = UDim2.new(0.5, 5, 1, -36)
UI.baitClearButton.Size = UDim2.new(0.5, -15, 0, 27)
UI.baitClearButton.BackgroundColor3 = UI.C.row

table.insert(connections, UI.baitShowAllButton.Activated:Connect(function()
    for _, baitName in ipairs(BAIT_NAMES) do
        selectedBaits[baitName] = true
    end
    schedulePersistentSave()
    UI.updateBaitFilters()
    if baitEspEnabled then scanBaits() end
end))
table.insert(connections, UI.baitClearButton.Activated:Connect(function()
    for _, baitName in ipairs(BAIT_NAMES) do
        selectedBaits[baitName] = false
    end
    schedulePersistentSave()
    clearAllBaitESP()
    UI.updateBaitFilters()
    updateBaitStatus()
end))

-- Individual bait visibility controls (separate from the global HIGHLIGHTS / NAMES toggles).
do
    local highlightsInitial = uiSettings.baitHighlightsOn ~= false
    local labelsInitial = uiSettings.baitLabelsOn ~= false
    UI.baitHighlightToggle = UI.makeToggle(UI.baitPage, "BaitHighlightToggle", "BAIT HIGHLIGHTS: " .. (highlightsInitial and "ON" or "OFF"), 12, 0, 250, highlightsInitial, 27)
    UI.baitHighlightToggle.Position = UDim2.new(0, 8, 1, -70)
    UI.baitHighlightToggle.Size = UDim2.new(0.5, -12, 0, 27)
    UI.baitLabelToggle = UI.makeToggle(UI.baitPage, "BaitLabelToggle", "BAIT LABELS: " .. (labelsInitial and "ON" or "OFF"), 0, 0, 250, labelsInitial, 27)
    UI.baitLabelToggle.Position = UDim2.new(0.5, 4, 1, -70)
    UI.baitLabelToggle.Size = UDim2.new(0.5, -12, 0, 27)
    table.insert(connections, UI.baitHighlightToggle.Activated:Connect(function()
        uiSettings.baitHighlightsOn = not (uiSettings.baitHighlightsOn ~= false)
        UI.updateVisualToggleButton(UI.baitHighlightToggle, "BAIT HIGHLIGHTS", uiSettings.baitHighlightsOn ~= false)
        UI.refreshESPVisualState()
        UI.refreshSettingButtons()
        schedulePersistentSave()
    end))
    table.insert(connections, UI.baitLabelToggle.Activated:Connect(function()
        uiSettings.baitLabelsOn = not (uiSettings.baitLabelsOn ~= false)
        UI.updateVisualToggleButton(UI.baitLabelToggle, "BAIT LABELS", uiSettings.baitLabelsOn ~= false)
        UI.refreshESPVisualState()
        UI.refreshSettingButtons()
        schedulePersistentSave()
    end))
end

UI.setBaitESP = function(enabled)
    baitEspEnabled = enabled
    savedBaitEspEnabled = enabled
    schedulePersistentSave()
    UI.baitEspButton.Text = enabled and "BAIT ESP: ON" or "BAIT ESP: OFF"
    UI.baitEspButton.BackgroundColor3 = enabled and UI.C.teal or UI.C.rowHover
    if enabled then
        if #workspaceConnections == 0 then
            connectWorkspaceEvents()
        end
        scanBaits()
        startDistanceUpdater()
    else
        baitScanGeneration += 1
        clearAllBaitESP()
        if not espEnabled then
            updaterGeneration += 1
        end
    end
    updateBaitStatus()
end

table.insert(connections, UI.baitEspButton.Activated:Connect(function()
    if running then
        UI.setBaitESP(not baitEspEnabled)
    end
end))
UI.updateBaitFilters()
UI.baitSearchBox.Visible = uiSettings.baitSearch ~= false
table.insert(connections, UI.baitSearchBox:GetPropertyChangedSignal("Text"):Connect(function() UI.updateBaitFilters() end))
updateBaitStatus()

-- Visuals page ---------------------------------------------------------------
UI.makePageTitle(UI.visualPage, "Visuals")
UI.themeModeLabel = UI.make("TextLabel", {
    Name = "GuiThemeLabel",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(14, 42),
    Size = UDim2.new(1, -28, 0, 17),
    Font = Enum.Font.GothamSemibold,
    Text = "GUI THEME",
    TextColor3 = UI.C.muted,
    TextSize = 10,
    TextXAlignment = Enum.TextXAlignment.Left,
}, UI.visualPage)

UI.themeModeLabel.Text = "INTERFACE STYLE"
UI.graniteThemeButton = UI.makeRowButton(UI.visualPage, "GraniteTheme", "DARK / WHITE GRANITE  ·  ACTIVE", 64, 30)
UI.graniteThemeButton.Position = UDim2.fromOffset(12, 64)
UI.graniteThemeButton.Size = UDim2.new(1, -24, 0, 30)
UI.graniteThemeButton.TextSize = 10
UI.graniteThemeButton.BackgroundColor3 = UI.C.rowHover
UI.themeModeHint = UI.make("TextLabel", {
    Name = "GuiThemeHint",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(14, 97),
    Size = UDim2.new(1, -28, 0, 17),
    Font = Enum.Font.Gotham,
    Text = "Fixed monochrome interface palette · same appearance on every map.",
    TextColor3 = UI.C.muted,
    TextSize = 9,
    TextXAlignment = Enum.TextXAlignment.Left,
}, UI.visualPage)

UI.clearWaterButton = UI.makeRowButton(UI.visualPage, "ClearWaterButton", "CLEAR WATER: OFF", 121, 38)
UI.waterDescription = UI.make("TextLabel", {
    Name = "WaterDescription",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(15, 168),
    Size = UDim2.new(1, -30, 0, 53),
    Font = Enum.Font.Gotham,
    Text = "Sets Terrain water to fully transparent, removes haze/post effects and named underwater overlays, then restores the original visuals when turned off.",
    TextColor3 = UI.C.muted,
    TextSize = 10,
    TextWrapped = true,
    TextXAlignment = Enum.TextXAlignment.Left,
    TextYAlignment = Enum.TextYAlignment.Top,
}, UI.visualPage)
UI.visualStatus = UI.make("TextLabel", {
    Name = "VisualStatus",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(15, 226),
    Size = UDim2.new(1, -30, 0, 43),
    Font = Enum.Font.Gotham,
    Text = "Original lighting and water settings are preserved.",
    TextColor3 = UI.C.muted,
    TextSize = 10,
    TextWrapped = true,
    TextXAlignment = Enum.TextXAlignment.Left,
}, UI.visualPage)

UI.espDisplayCaption = UI.make("TextLabel", {
    Name = "ESPDisplayCaption",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(14, 273),
    Size = UDim2.new(1, -28, 0, 18),
    Font = Enum.Font.GothamBold,
    Text = "ESP DISPLAY & PERFORMANCE",
    TextColor3 = UI.C.muted,
    TextSize = 9,
    TextXAlignment = Enum.TextXAlignment.Left,
}, UI.visualPage)

UI.makeVisualToggle = function(name, text, x, y, width, initial)
    return UI.makeToggle(UI.visualPage, name, text, x, y, width, initial, 29)
end

UI.highlightToggle = UI.makeVisualToggle("HighlightToggle", "HIGHLIGHTS: ON", 12, 294, 250, showHighlights)
UI.namesToggle = UI.makeVisualToggle("NamesToggle", "NAMES: ON", 270, 294, 250, showNames)
UI.distanceToggle = UI.makeVisualToggle("DistanceToggle", "DISTANCE: ON", 12, 329, 250, showDistance)
UI.tracerToggle = UI.makeVisualToggle("TracerToggle", "TRACERS: OFF", 270, 329, 250, tracerEnabled)

UI.rangeButton = UI.makeRowButton(UI.visualPage, "RangeButton", "ESP RANGE: 1500 STUDS  ·  CLICK TO CYCLE", 365, 29)
UI.rangeButton.Position = UDim2.fromOffset(12, 364)
UI.rangeButton.Size = UDim2.new(1, -24, 0, 29)
UI.rangeButton.TextSize = 9

UI.profileButton = UI.makeRowButton(UI.visualPage, "ProfileButton", "PROFILE: BALANCED  ·  CLICK TO CYCLE", 400, 29)
UI.profileButton.Position = UDim2.fromOffset(12, 399)
UI.profileButton.Size = UDim2.new(1, -24, 0, 29)
UI.profileButton.TextSize = 9

UI.tracerOriginButton = UI.makeRowButton(UI.visualPage, "TracerOriginButton", "TRACER ORIGIN: BOTTOM  ·  CLICK TO SWITCH", 435, 29)
UI.tracerOriginButton.Position = UDim2.fromOffset(12, 434)
UI.tracerOriginButton.Size = UDim2.new(1, -24, 0, 29)
UI.tracerOriginButton.TextSize = 9

UI.tracerSmoothingButton = UI.makeRowButton(UI.visualPage, "TracerSmoothingButton", "TRACER SMOOTHING: 72%  ·  CLICK TO CYCLE", 469, 29)
UI.tracerSmoothingButton.Position = UDim2.fromOffset(12, 469)
UI.tracerSmoothingButton.Size = UDim2.new(1, -24, 0, 29)
UI.tracerSmoothingButton.TextSize = 9
UI.tracerSmoothingSteps = {0.35, 0.55, 0.72, 0.88}
UI.updateTracerSmoothingButton = function()
    UI.tracerSmoothingButton.Text = string.format("TRACER SMOOTHING: %d%%  ·  CLICK TO CYCLE", math.floor(TRACER_SMOOTHNESS * 100 + 0.5))
end
table.insert(connections, UI.tracerSmoothingButton.Activated:Connect(function()
    local currentIndex = 1
    for index, value in ipairs(UI.tracerSmoothingSteps) do
        if math.abs(TRACER_SMOOTHNESS - value) < 0.02 then
            currentIndex = index
            break
        end
    end
    local nextIndex = currentIndex % #UI.tracerSmoothingSteps + 1
    TRACER_SMOOTHNESS = UI.tracerSmoothingSteps[nextIndex]
    UI.updateTracerSmoothingButton()
    schedulePersistentSave()
end))
UI.updateTracerSmoothingButton()

UI.tracerPresetOrder = { "Default", "Minimal", "Glow", "Long-Range" }
UI.tracerPresetName = "Default"
UI.tracerPresets = {
    ["Default"] = { tracerThickness = 2, tracerEndpoint = 7, tracerGlowTransparency = 0.72, tracerLineTransparency = 0.08, tracerDistanceFade = true, tracerPulse = false, tracerGradient = false, tracerMaxTargets = 40, skipTracerWhenFar = true },
    ["Minimal"] = { tracerThickness = 1, tracerEndpoint = 4, tracerGlowTransparency = 1, tracerLineTransparency = 0.25, tracerDistanceFade = false, tracerPulse = false, tracerGradient = false, tracerMaxTargets = 16, skipTracerWhenFar = true },
    ["Glow"] = { tracerThickness = 3, tracerEndpoint = 9, tracerGlowTransparency = 0.5, tracerLineTransparency = 0.05, tracerDistanceFade = true, tracerPulse = true, tracerGradient = true, tracerMaxTargets = 40, skipTracerWhenFar = true },
    ["Long-Range"] = { tracerThickness = 2, tracerEndpoint = 8, tracerGlowTransparency = 0.72, tracerLineTransparency = 0.08, tracerDistanceFade = true, tracerPulse = false, tracerGradient = false, tracerMaxTargets = 60, skipTracerWhenFar = false },
}
UI.tracerPresetButton = UI.makeRowButton(UI.visualPage, "TracerPresetButton", "TRACER PRESET: DEFAULT  ·  CLICK TO CYCLE", 503, 27)
UI.tracerPresetButton.Position = UDim2.fromOffset(12, 503)
UI.tracerPresetButton.Size = UDim2.new(1, -24, 0, 27)
UI.tracerPresetButton.TextSize = 9
UI.applyTracerPreset = function(name)
    local preset = UI.tracerPresets[name]
    if not preset then return end
    UI.tracerPresetName = name
    for key, value in pairs(preset) do
        uiSettings[key] = value
    end
    UI.tracerPresetButton.Text = "TRACER PRESET: " .. string.upper(name) .. "  ·  CLICK TO CYCLE"
    UI.applyTracerSettings()
    UI.refreshSettingButtons()
    if espEnabled and tracerEnabled then updateTracers() end
    schedulePersistentSave()
end
table.insert(connections, UI.tracerPresetButton.Activated:Connect(function()
    local index = table.find(UI.tracerPresetOrder, UI.tracerPresetName) or 1
    local nextName = UI.tracerPresetOrder[index % #UI.tracerPresetOrder + 1]
    UI.applyTracerPreset(nextName)
    UI.markProfileCustomIfNeeded("tracerMaxTargets")
end))

-- Settings page ---------------------------------------------------------------
UI.makePageTitle(UI.settingsPage, "Settings")
UI.settingsSearchBox = UI.make("TextBox", {
    Name = "SettingsSearch", Position = UDim2.fromOffset(10, 40), Size = UDim2.new(1, -108, 0, 26),
    BackgroundColor3 = UI.C.row, BorderSizePixel = 0, ClearTextOnFocus = false,
    Font = Enum.Font.Gotham, Text = "", PlaceholderText = "Search settings...",
    PlaceholderColor3 = UI.C.muted, TextColor3 = UI.C.sand, TextSize = 10,
    TextXAlignment = Enum.TextXAlignment.Left,
}, UI.settingsPage)
UI.make("UICorner", {CornerRadius=UDim.new(0,5)}, UI.settingsSearchBox)
UI.settingsResetButton = UI.makeRowButton(UI.settingsPage, "SettingsReset", "RESET", 40, 26)
UI.settingsResetButton.AnchorPoint = Vector2.new(1, 0)
UI.settingsResetButton.Position = UDim2.new(1, -10, 0, 40)
UI.settingsResetButton.Size = UDim2.fromOffset(88, 26)
UI.settingsResetButton.TextSize = 10
UI.settingsResetArmed = false
table.insert(connections, UI.settingsResetButton.Activated:Connect(function()
    if not running then return end
    if not UI.settingsResetArmed then
        UI.settingsResetArmed = true
        UI.settingsResetButton.Text = "CONFIRM RESET"
        task.delay(3, function()
            UI.settingsResetArmed = false
            if UI.settingsResetButton and UI.settingsResetButton.Parent then
                UI.settingsResetButton.Text = "RESET"
            end
        end)
        return
    end
    UI.settingsResetArmed = false
    UI.settingsResetButton.Text = "RESET"
    UI.resetSettingsToDefaults()
end))
table.insert(connections, UI.settingsSearchBox:GetPropertyChangedSignal("Text"):Connect(function()
    UI.refreshSettingButtons()
end))
UI.settingsScroll = UI.make("ScrollingFrame", {
    Name = "SettingsScroll",
    Position = UDim2.fromOffset(10, 72),
    Size = UDim2.new(1, -20, 1, -82),
    BackgroundTransparency = 1,
    BorderSizePixel = 0,
    ScrollBarThickness = 5,
    ScrollBarImageColor3 = Color3.fromRGB(150, 154, 160),
    CanvasSize = UDim2.fromOffset(0, 0),
    AutomaticCanvasSize = Enum.AutomaticSize.Y,
}, UI.settingsPage)
UI.settingsLayout = UI.make("UIListLayout", {
    Padding = UDim.new(0, 6),
    SortOrder = Enum.SortOrder.LayoutOrder,
}, UI.settingsScroll)
UI.make("UIPadding", {
    PaddingTop = UDim.new(0, 3), PaddingBottom = UDim.new(0, 8),
    PaddingLeft = UDim.new(0, 2), PaddingRight = UDim.new(0, 5),
}, UI.settingsScroll)

UI.fontChoices = {
    Gotham = { regular = Enum.Font.Gotham, semibold = Enum.Font.GothamSemibold, bold = Enum.Font.GothamBold },
    SourceSans = { regular = Enum.Font.SourceSans, semibold = Enum.Font.SourceSansSemibold, bold = Enum.Font.SourceSansBold },
    Code = { regular = Enum.Font.Code, semibold = Enum.Font.Code, bold = Enum.Font.Code },
}
UI.applyFontChoice = function()
    if not gui then return end
    local family = UI.fontChoices[uiSettings.font] or UI.fontChoices.Gotham
    for _, object in ipairs(gui:GetDescendants()) do
        if object:IsA("TextLabel") or object:IsA("TextButton") or object:IsA("TextBox") then
            local baseWeight = object:GetAttribute("ReelPanelBaseFontWeight")
            if not baseWeight then
                local fontName = tostring(object.Font)
                baseWeight = "regular"
                if fontName:find("Semibold", 1, true) or fontName:find("Medium", 1, true) then
                    baseWeight = "semibold"
                elseif fontName:find("Bold", 1, true) then
                    baseWeight = "bold"
                end
                object:SetAttribute("ReelPanelBaseFontWeight", baseWeight)
            end
            object.Font = family[baseWeight] or family.regular
        end
    end
end
UI.applyTextScale = function()
    for _, object in ipairs(gui:GetDescendants()) do
        if object:IsA("TextLabel") or object:IsA("TextButton") or object:IsA("TextBox") then
            local base = object:GetAttribute("ReelPanelBaseTextSize")
            if not base then
                base = object.TextSize
                object:SetAttribute("ReelPanelBaseTextSize", base)
            end
            object.TextSize = math.clamp(math.floor(base * uiSettings.textScale + 0.5), 8, 24)
        end
    end
end
UI.applyContrast = function()
    if not gui then return end
    for _, object in ipairs(gui:GetDescendants()) do
        if object:IsA("TextLabel") or object:IsA("TextButton") or object:IsA("TextBox") then
            -- Remember each object's own colour so turning high contrast off
            -- restores the designed states instead of flattening every label.
            local baseColor = object:GetAttribute("ReelPanelBaseTextColor")
            if typeof(baseColor) ~= "Color3" then
                baseColor = object.TextColor3
                object:SetAttribute("ReelPanelBaseTextColor", baseColor)
            end
            object.TextColor3 = uiSettings.highContrast and Color3.fromRGB(255, 255, 255) or baseColor
        elseif object:IsA("UIStroke") then
            object.Transparency = uiSettings.highContrast and 0.25 or 0.55
        end
    end
end
UI.applySidebarMode = function()
    local collapsed = uiSettings.compactSidebar == true
    UI.sidebar.Size = UDim2.new(0, collapsed and 48 or 138, 1, 0)
    UI.contentHost.Position = UDim2.fromOffset(collapsed and 56 or 146, 8)
    UI.contentHost.Size = UDim2.new(1, -(collapsed and 64 or 154), 1, -16)
    for name, button in pairs(UI.navButtons) do
        if not UI.navFullTexts then UI.navFullTexts = {} end
        UI.navFullTexts[name] = UI.navFullTexts[name] or button.Text
        if collapsed then
            button.Text = "  " .. string.sub(name, 1, 1)
            button.TextXAlignment = Enum.TextXAlignment.Center
        else
            button.Text = UI.navFullTexts[name]
            button.TextXAlignment = Enum.TextXAlignment.Left
        end
    end
end
UI.applyLabelSettings = function()
    for instance, entry in pairs(tracked) do
        entry.meta = UI.computeFishMeta(instance)
        if entry.billboard then
            entry.billboard.Size = UDim2.fromOffset(uiSettings.fishLabelWidth, 34)
            entry.billboard.StudsOffset = Vector3.new(0, uiSettings.fishLabelOffset, 0)
            if entry.billboard.MaxDistance ~= MAX_ESP_DISTANCE then
                entry.billboard.MaxDistance = MAX_ESP_DISTANCE
            end
        end
        if entry.label then
            entry.label.TextSize = uiSettings.fishLabelSize
            entry.label.BackgroundTransparency = uiSettings.fishLabelBackgroundEnabled == false and 1 or uiSettings.fishLabelBackground
            entry.label.TextStrokeTransparency = uiSettings.fishLabelShadow == false and 1 or uiSettings.fishLabelStroke
            entry.label.TextXAlignment = uiSettings.fishLabelAlignment == "Left" and Enum.TextXAlignment.Left or Enum.TextXAlignment.Center
            local corner = entry.label:FindFirstChildOfClass("UICorner")
            if corner then corner.CornerRadius = UDim.new(0, uiSettings.labelCornerRadius) end
            entry.lastLabelText = nil
            UI.applyFishLabelText(entry)
        end
        if entry.highlight then
            local fill, outline = getFishPresetColor(instance)
            entry.highlight.FillColor = fill
            entry.highlight.OutlineColor = outline
            entry.highlight.FillTransparency = uiSettings.fishFillEnabled == false and 1 or uiSettings.highlightFill
            entry.highlight.OutlineTransparency = uiSettings.fishOutlineEnabled == false and 1 or uiSettings.highlightOutline
        end
    end
    for _, entry in pairs(trackedBaits) do
        if entry.billboard then
            entry.billboard.Size = UDim2.fromOffset(uiSettings.baitLabelWidth, 30)
            entry.billboard.StudsOffset = Vector3.new(0, uiSettings.baitLabelOffset, 0)
        end
        if entry.label then
            entry.label.TextSize = uiSettings.baitLabelSize
            entry.label.BackgroundTransparency = uiSettings.baitLabelBackgroundEnabled == false and 1 or (uiSettings.baitLabelBackground or 0.12)
            entry.label.TextStrokeTransparency = uiSettings.baitLabelShadow == false and 1 or 0.72
            local corner = entry.label:FindFirstChildOfClass("UICorner")
            if corner then corner.CornerRadius = UDim.new(0, uiSettings.labelCornerRadius) end
            entry.lastLabelText = nil
            UI.applyBaitLabelText(entry)
        end
        UI.applyBaitColor(entry)
    end
end

UI.applyFishColors = function()
    for instance, entry in pairs(tracked) do
        if entry.highlight then
            local fill, outline = getFishPresetColor(instance)
            entry.highlight.FillColor = fill
            entry.highlight.OutlineColor = outline
        end
    end
end

UI.applyBaitColors = function()
    for _, entry in pairs(trackedBaits) do
        UI.applyBaitColor(entry)
    end
end

UI.applyTracerSettings = function()
    for _, entry in pairs(tracked) do
        applyTracerStyle(entry)
    end
end

UI.settingDefinitions = {
    {key="cornerRadius", label="Window corner radius", values={6,9,12,16}, format=function(v) return v.." px" end},
    {key="panelTransparency", label="Panel transparency", values={0,0.05,0.10,0.18,0.25}, format=function(v) return math.floor(v*100).."%" end},
    {key="font", label="Interface font", values={"Gotham","SourceSans","Code"}, format=function(v) return v end},
    {key="textScale", label="Text scale", values={0.85,0.95,1,1.1,1.2}, format=function(v) return math.floor(v*100).."%" end},
    {key="highContrast", label="High contrast text", values={false,true}, format=function(v) return v and "ON" or "OFF" end},
    {key="compactSidebar", label="Compact sidebar", values={false,true}, format=function(v) return v and "ON" or "OFF" end},
    {key="animationsEnabled", label="Interface animations", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="animationSpeed", label="Animation speed", values={0.5,0.75,1,1.25,1.5,1.75}, format=function(v) return string.format("%.2fx",v) end},
    {key="pageTransition", label="Page transition duration", values={0.08,0.14,0.20,0.24,0.32,0.45}, format=function(v) return string.format("%.2fs",v) end},
    {key="hoverEffects", label="Button hover effects", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="fishLabelSize", label="Fish label text size", values={9,10,11,12,14,16,18}, format=function(v) return v.." px" end},
    {key="fishLabelWidth", label="Fish label width", values={120,140,160,180,200,220,240}, format=function(v) return v.." px" end},
    {key="fishLabelOffset", label="Fish label height offset", values={1,1.5,2,2.5,3,4,5}, format=function(v) return tostring(v).." studs" end},
    {key="fishLabelBackground", label="Fish label background opacity", values={0,0.1,0.18,0.3,0.45,0.6,0.8}, format=function(v) return math.floor((1-v)*100).."% opaque" end},
    {key="fishLabelStroke", label="Fish label text stroke", values={0,0.25,0.5,0.7,0.85,1}, format=function(v) return math.floor((1-v)*100).."%" end},
    {key="highlightFill", label="Fish highlight fill transparency", values={0.35,0.5,0.68,0.8,0.9,1}, format=function(v) return math.floor(v*100).."%" end},
    {key="highlightOutline", label="Fish highlight outline transparency", values={0,0.05,0.15,0.3,0.5,0.75,1}, format=function(v) return math.floor(v*100).."%" end},
    {key="baitLabelSize", label="Bait label text size", values={9,10,11,12,14,16,18}, format=function(v) return v.." px" end},
    {key="baitLabelWidth", label="Bait label width", values={120,140,160,178,200,220,240,260}, format=function(v) return v.." px" end},
    {key="baitLabelOffset", label="Bait label height offset", values={1,1.5,2,2.2,2.5,3,4,5}, format=function(v) return tostring(v).." studs" end},
    {key="tracerThickness", label="Tracer line thickness", values={1,2,3,4,5,6}, format=function(v) return v.." px" end},
    {key="tracerEndpoint", label="Tracer endpoint size", values={4,5,6,7,8,10,12,14,16}, format=function(v) return v.." px" end},
    {key="tracerGlowTransparency", label="Tracer glow transparency", values={0.35,0.5,0.65,0.72,0.8,0.9,1}, format=function(v) return math.floor(v*100).."%" end},
    {key="tracerLineTransparency", label="Tracer line transparency", values={0,0.05,0.08,0.15,0.25,0.4,0.6,0.8}, format=function(v) return math.floor(v*100).."%" end},
    {key="labelCornerRadius", label="ESP label corner radius", values={0,3,6,9,12,14}, format=function(v) return v.." px" end},
    {key="showCategoryBadge", label="Show fish size/category badge", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="showRarityBadge", label="Show rarity badge from model metadata", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="showWeightMetadata", label="Fish weight ESP · show available weight", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="fishColorPreset", label="Fish highlight color preset", values={"Map","Monochrome","Rarity"}, format=function(v) return v end},
    {key="tracerColorPreset", label="Tracer color preset", values={"Map","White","Gold","Cyan","Pink"}, format=function(v) return v end},
    {key="tracerGradient", label="Tracer gradient", values={false,true}, format=function(v) return v and "ON" or "OFF" end},
    {key="tracerDistanceFade", label="Tracer distance fade", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="adaptiveTracerLimit", label="Adaptive tracer target cap", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="tracerMaxTargets", label="Maximum tracer targets", values={8,16,24,32,40,60,80,100}, format=function(v) return tostring(v) end},
    {key="rarityFilter", label="Rarity filter (metadata only)", values={"All","Common","Uncommon","Rare","Epic","Legendary","Mythical"}, format=function(v) return v end},
    {key="sizeFilter", label="Fish size filter (metadata/weight)", values={"All","Small","Medium","Large","Huge"}, format=function(v) return v end},
    {key="favoritesOnly", label="Show favorites only in list", values={false,true}, format=function(v) return v and "ON" or "OFF" end},
    {key="hideCommon", label="Hide common fish (metadata only)", values={false,true}, format=function(v) return v and "ON" or "OFF" end},
    {key="legendaryOnly", label="Legendary-only ESP (metadata only)", values={false,true}, format=function(v) return v and "ON" or "OFF" end},
    {key="mythicalOnly", label="Mythical-only ESP (metadata only)", values={false,true}, format=function(v) return v and "ON" or "OFF" end},
    {key="fishSearch", label="Fish list search enabled", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="baitColorPreset", label="Bait highlight color preset", values={"Gold","White","Cyan"}, format=function(v) return v end},
    {key="tracerFadeStart", label="Tracer fade start distance", values={0.25,0.4,0.55,0.7,0.8}, format=function(v) return math.floor(v*100).."%" end},
    {key="tracerFadeEnd", label="Tracer fade end distance", values={0.75,0.85,0.9,0.95,1}, format=function(v) return math.floor(v*100).."%" end},
    {key="fishLabelAlignment", label="Fish label alignment", values={"Center","Left"}, format=function(v) return v end},
    {key="espPreset", label="ESP preset slot", values={"Default","Compact","Detailed","Low-End"}, format=function(v) return v end},
    {key="tracerPulse", label="Tracer pulse animation", values={false,true}, format=function(v) return v and "ON" or "OFF" end},
    {key="favoriteQuickFilter", label="Favorite quick-filter shortcut", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="showModelMetadata", label="Show available model metadata", values={false,true}, format=function(v) return v and "ON" or "OFF" end},
    {key="speciesTracerColor", label="Per-species tracer palette mode", values={false,true}, format=function(v) return v and "ON" or "OFF" end},
    -- Pack 3 / Map features (10)
    {key="autoMapFilter", label="Map controls · enable automatic region filtering", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="mapRegionOverride", label="Map controls · region override", values={"Auto","Florida","Japan"}, format=function(v) return v end},
    {key="mapToastNotifications", label="Map controls · detection notifications", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="mapShowRegionCounts", label="Map controls · show region species counts", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="mapRefreshButton", label="Map controls · show refresh action", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="mapAutoSelectOnDetection", label="Map controls · auto-select detected region", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="mapShowDetectionStatus", label="Map controls · show detected map status", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="mapTrackUnknownRegion", label="Map controls · assign unknown models to active map", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="mapRescanOnRefresh", label="Map controls · refresh known species regions", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="mapKeepManualFilter", label="Map controls · keep manually chosen filter", values={false,true}, format=function(v) return v and "ON" or "OFF" end},
    -- Pack 3 / Bait ESP features (10)
    {key="baitSearch", label="Bait ESP · enable bait search", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="baitShowDistance", label="Bait ESP · show bait distance", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="baitLabelShowType", label="Bait ESP · show bait type in label", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="baitLabelBackground", label="Bait ESP · label background transparency", values={0,0.1,0.2,0.35,0.5,0.7}, format=function(v) return math.floor(v*100).."%" end},
    {key="baitHighlightFill", label="Bait ESP · highlight fill transparency", values={0.35,0.5,0.65,0.72,0.85,1}, format=function(v) return math.floor(v*100).."%" end},
    {key="baitHighlightOutline", label="Bait ESP · highlight outline transparency", values={0,0.05,0.15,0.3,0.5,0.75,1}, format=function(v) return math.floor(v*100).."%" end},
    {key="baitMaxDistance", label="Bait ESP · maximum distance", values={250,500,750,1000,1500,2500,4000,6000}, format=function(v) return v.." studs" end},
    {key="baitMaxTargets", label="Bait ESP · maximum tracked bait", values={25,50,75,100,150,200,300,500}, format=function(v) return tostring(v) end},
    {key="baitSelectedOnly", label="Bait ESP · show selected bait only in list", values={false,true}, format=function(v) return v and "ON" or "OFF" end},
    {key="baitDistanceFade", label="Bait ESP · fade labels by distance", values={false,true}, format=function(v) return v and "ON" or "OFF" end},
    -- Pack 3 / Performance features (5)
    {key="maxTrackedFish", label="Performance · maximum tracked fish", values={50,100,200,300,400,600,800,1000}, format=function(v) return tostring(v) end},
    {key="maxTrackedBaits", label="Performance · maximum tracked bait", values={25,50,75,100,150,250,350,500}, format=function(v) return tostring(v) end},
    {key="scanBatchSize", label="Performance · scan batch size", values={20,40,60,80,120,160,220,300}, format=function(v) return tostring(v) end},
    {key="distanceUpdateInterval", label="Performance · distance refresh interval", values={0.5,1,1.5,2.25,3,4,6,8}, format=function(v) return string.format("%.2fs",v) end},
    {key="performanceSafeMode", label="Performance · safe low-end overlay mode", values={false,true}, format=function(v) return v and "ON" or "OFF" end},
    -- Pack 4 / Performance (5)
    {key="skipTracerWhenFar", label="Performance · skip distant tracer targets", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="tracerDistanceLimit", label="Performance · tracer distance limit", values={500,1000,1500,2000,2500,3500,5000}, format=function(v) return v.." studs" end},
    {key="hideOffscreenTracers", label="Performance · hide off-screen tracer work", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="reduceEffectsInSafeMode", label="Performance · reduce effects in safe mode", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="limitLabelUpdates", label="Performance · throttle label refreshes", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    -- Pack 4 / Convenience (5)
    {key="showFishCountStatus", label="Convenience · show tracked fish count", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="showBaitCountStatus", label="Convenience · show tracked bait count", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="showStatusNotifications", label="Convenience · status notifications", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="keepPanelOpenOnRespawn", label="Convenience · keep panel across respawns", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="rescanAfterRespawn", label="Convenience · rescan ESP after respawn", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    -- Pack 4 / Visual polish (10)
    {key="fishShowDistance", label="Fish labels · show distance", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="fishLabelFade", label="Fish labels · distance fade", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="fishOutlineEnabled", label="Fish highlights · outline", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="fishFillEnabled", label="Fish highlights · fill", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="baitOutlineEnabled", label="Bait highlights · outline", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="baitFillEnabled", label="Bait highlights · fill", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="fishLabelBackgroundEnabled", label="Fish labels · background panel", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="baitLabelBackgroundEnabled", label="Bait labels · background panel", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="fishLabelShadow", label="Fish labels · text stroke", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="baitLabelShadow", label="Bait labels · text stroke", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    -- Pack 4 / Reliability (5)
    {key="clearStaleOnRefresh", label="Reliability · clear stale ESP on refresh", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="confirmBeforeUnload", label="Reliability · confirm before unload", values={false,true}, format=function(v) return v and "ON" or "OFF" end},
    {key="restoreVisualsOnUnload", label="Reliability · restore visuals on unload", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="labelUpdateInterval", label="Reliability · label refresh interval", values={0.25,0.5,0.75,1,1.5,2}, format=function(v) return string.format("%.2fs",v) end},

    {key="tracerFPS", label="Tracer update rate (FPS)", values={8,12,16,20,24,30}, format=function(v) return tostring(v).." FPS" end},
    {key="weightUnit", label="Fish weight unit", values={"Auto","lb","kg"}, format=function(v) return v end},
    {key="distanceFormat", label="Distance text format", values={"Full","Short","Plain"}, format=function(v) return v end},
    {key="fishLabelLayout", label="Fish label layout", values={"Standard","Compact","Detailed","Minimal"}, format=function(v) return v end},
    {key="baitHighlightsOn", label="Bait ESP · bait highlights", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
    {key="baitLabelsOn", label="Bait ESP · bait labels", values={true,false}, format=function(v) return v and "ON" or "OFF" end},
}

UI.settingDefinitionByKey = {}
for _, definition in ipairs(UI.settingDefinitions) do
    UI.settingDefinitionByKey[definition.key] = definition
end

-- Central behaviour table. Every change goes through UI.settingHandlers so the
-- settings page, reset and presets behave identically.
UI.settingHandlers = {}

UI.settingHandlers.cornerRadius = function(v)
    UI.mainCorner.CornerRadius = UDim.new(0, v)
end
UI.settingHandlers.panelTransparency = function(v)
    if UI.main.Visible then UI.main.BackgroundTransparency = v end
end
UI.settingHandlers.font = function() UI.applyFontChoice() end
UI.settingHandlers.textScale = function() UI.applyTextScale() end
UI.settingHandlers.highContrast = function() UI.applyContrast() end
UI.settingHandlers.compactSidebar = function() UI.applySidebarMode() end

local labelSettingKeys = {
    "fishLabelSize", "fishLabelWidth", "fishLabelOffset", "fishLabelBackground", "fishLabelStroke",
    "highlightFill", "highlightOutline", "baitLabelSize", "baitLabelWidth", "baitLabelOffset",
    "baitLabelBackground", "baitHighlightFill", "baitHighlightOutline", "labelCornerRadius",
    "showCategoryBadge", "showRarityBadge", "showWeightMetadata", "showModelMetadata",
    "fishLabelAlignment", "fishLabelLayout", "weightUnit", "distanceFormat",
    "fishShowDistance", "fishLabelFade", "fishOutlineEnabled", "fishFillEnabled",
    "baitOutlineEnabled", "baitFillEnabled", "fishLabelBackgroundEnabled", "baitLabelBackgroundEnabled",
    "fishLabelShadow", "baitLabelShadow", "baitShowDistance", "baitLabelShowType", "baitDistanceFade",
    "baitHighlightsOn", "baitLabelsOn",
}
for _, key in ipairs(labelSettingKeys) do
    UI.settingHandlers[key] = function()
        UI.applyLabelSettings()
        if espEnabled then updateDistances() end
        if baitEspEnabled then updateBaitDistances() end
    end
end

local tracerSettingKeys = {
    "tracerThickness", "tracerEndpoint", "tracerGlowTransparency", "tracerLineTransparency",
    "tracerColorPreset", "speciesTracerColor", "tracerGradient", "tracerDistanceFade",
    "adaptiveTracerLimit", "tracerMaxTargets", "tracerFadeStart", "tracerFadeEnd", "tracerPulse",
    "skipTracerWhenFar", "tracerDistanceLimit", "hideOffscreenTracers", "reduceEffectsInSafeMode",
}
for _, key in ipairs(tracerSettingKeys) do
    UI.settingHandlers[key] = function()
        UI.applyTracerSettings()
        if espEnabled and tracerEnabled then updateTracers() end
    end
end
UI.settingHandlers.tracerFPS = function()
    TRACER_FPS = uiSettings.tracerFPS
    if espEnabled and tracerEnabled then startTracerUpdater() end
end
UI.settingHandlers.fishColorPreset = function()
    UI.applyFishColors()
end
UI.settingHandlers.baitColorPreset = function()
    UI.applyBaitColors()
end

-- Fish filters (incremental: only mismatching fish are removed, then the cache is scanned)
local filterSettingKeys = { "rarityFilter", "sizeFilter", "hideCommon", "legendaryOnly", "mythicalOnly" }
for _, key in ipairs(filterSettingKeys) do
    UI.settingHandlers[key] = function()
        UI.applyFishFiltersIncremental()
    end
end
for _, key in ipairs({ "favoritesOnly", "favoriteQuickFilter", "fishSearch" }) do
    UI.settingHandlers[key] = function() UI.updateFilterUI() end
end

-- Bait list / limits
for _, key in ipairs({ "baitSearch", "baitSelectedOnly" }) do
    UI.settingHandlers[key] = function()
        if UI.baitSearchBox then UI.baitSearchBox.Visible = uiSettings.baitSearch ~= false end
        UI.updateBaitFilters()
    end
end
UI.settingHandlers.baitMaxDistance = function()
    local limit = math.min(MAX_ESP_DISTANCE, uiSettings.baitMaxDistance or MAX_ESP_DISTANCE)
    for _, entry in pairs(trackedBaits) do
        if entry.billboard then entry.billboard.MaxDistance = limit end
    end
    if baitEspEnabled then updateBaitDistances() end
end
for _, key in ipairs({ "baitMaxTargets", "maxTrackedBaits" }) do
    UI.settingHandlers[key] = function()
        if baitEspEnabled then UI.enforceBaitLimits() end
    end
end

-- Performance limits
UI.settingHandlers.maxTrackedFish = function()
    if espEnabled then UI.enforceFishLimits() end
end
UI.settingHandlers.scanBatchSize = function(v)
    SCAN_BATCH_SIZE = uiSettings.performanceSafeMode and math.min(v, 40) or v
end
UI.settingHandlers.distanceUpdateInterval = function(v)
    DISTANCE_UPDATE_INTERVAL = uiSettings.performanceSafeMode and math.max(v, 3) or v
end
UI.settingHandlers.performanceSafeMode = function(v)
    SCAN_BATCH_SIZE = v and math.min(uiSettings.scanBatchSize or SCAN_BATCH_SIZE, 40) or (uiSettings.scanBatchSize or SCAN_BATCH_SIZE)
    DISTANCE_UPDATE_INTERVAL = v and math.max(uiSettings.distanceUpdateInterval or DISTANCE_UPDATE_INTERVAL, 3) or (uiSettings.distanceUpdateInterval or DISTANCE_UPDATE_INTERVAL)
    UI.applyTracerSettings()
    if espEnabled then
        UI.enforceFishLimits()
        updateDistances()
    end
    if baitEspEnabled then
        UI.enforceBaitLimits()
        updateBaitDistances()
    end
end
UI.settingHandlers.limitLabelUpdates = function()
    if espEnabled then updateDistances() end
    if baitEspEnabled then updateBaitDistances() end
end
UI.settingHandlers.labelUpdateInterval = function()
    if espEnabled then updateDistances() end
    if baitEspEnabled then updateBaitDistances() end
end

-- ESP preset slots
UI.espPresets = {
    Default = {
        fishLabelSize = 12, fishLabelWidth = 160, fishLabelLayout = "Standard", tracerMaxTargets = 40,
        tracerPulse = false, tracerGradient = false, showModelMetadata = false,
        showRarityBadge = true, showCategoryBadge = true, showWeightMetadata = true,
    },
    Compact = {
        fishLabelSize = 10, fishLabelWidth = 140, fishLabelLayout = "Compact",
        tracerMaxTargets = 24, showModelMetadata = false,
    },
    Detailed = {
        fishLabelLayout = "Detailed", showModelMetadata = true, showRarityBadge = true,
        showCategoryBadge = true, showWeightMetadata = true, tracerMaxTargets = 60,
    },
    ["Low-End"] = {
        fishLabelLayout = "Compact", tracerMaxTargets = 12, tracerPulse = false,
        tracerGradient = false, adaptiveTracerLimit = true,
    },
}
UI.settingHandlers.espPreset = function(name)
    local preset = UI.espPresets[name]
    if not preset then return end
    for key, value in pairs(preset) do
        uiSettings[key] = value
    end
    UI.applyLabelSettings()
    UI.applyTracerSettings()
    if espEnabled and tracerEnabled then updateTracers() end
    UI.markProfileCustomIfNeeded("tracerMaxTargets")
end

-- Map controls
UI.settingHandlers.mapRegionOverride = function()
    UI.applyMapRegionOverride()
end
for _, key in ipairs({ "autoMapFilter", "mapAutoSelectOnDetection", "mapKeepManualFilter", "mapShowRegionCounts" }) do
    UI.settingHandlers[key] = function()
        if key == "autoMapFilter" and uiSettings.autoMapFilter and not uiSettings.mapKeepManualFilter then
            local override = uiSettings.mapRegionOverride
            if override ~= "Auto" then
                activeFishRegion = override
            elseif UI.detectedMapTheme == "Japan" or UI.detectedMapTheme == "Florida" then
                activeFishRegion = UI.detectedMapTheme
            end
        end
        if UI.updateFishRegionUI then UI.updateFishRegionUI() end
        UI.refreshMapStatus()
    end
end
UI.settingHandlers.mapShowDetectionStatus = function(v)
    if UI.mapStatus then UI.mapStatus.Visible = v end
end
UI.settingHandlers.mapRefreshButton = function(v)
    if UI.mapRefreshButton then UI.mapRefreshButton.Visible = v end
end

-- Status counters
UI.settingHandlers.showFishCountStatus = function() updateStatus() end
UI.settingHandlers.showBaitCountStatus = function() updateBaitStatus() end

-- Supporting actions -----------------------------------------------------------
UI.applyFishFiltersIncremental = function()
    local toClear = {}
    for instance, entry in pairs(tracked) do
        if not UI.fishPassesFilters(entry.species, entry.meta) then
            toClear[#toClear + 1] = instance
        end
    end
    for _, instance in ipairs(toClear) do
        clearESP(instance)
    end
    if espEnabled then scanFish() end
    updateStatus()
end

UI.enforceFishLimits = function()
    local cap = UI.effectiveFishCap()
    if trackedCount > cap then
        local remove = {}
        local overflow = trackedCount - cap
        for instance in pairs(tracked) do
            remove[#remove + 1] = instance
            if #remove >= overflow then break end
        end
        for _, instance in ipairs(remove) do
            clearESP(instance)
        end
    elseif espEnabled and trackedCount < cap then
        scanFish()
    end
    updateStatus()
end

UI.enforceBaitLimits = function()
    local cap = UI.effectiveBaitCap()
    if trackedBaitCount > cap then
        local remove = {}
        local overflow = trackedBaitCount - cap
        for instance in pairs(trackedBaits) do
            remove[#remove + 1] = instance
            if #remove >= overflow then break end
        end
        for _, instance in ipairs(remove) do
            clearBaitESP(instance)
        end
        updateBaitStatus()
    elseif baitEspEnabled and trackedBaitCount < cap then
        scanBaits()
    end
end

UI.addCustomSpecies = function(raw)
    local name = tostring(raw or ""):gsub("^%s+", ""):gsub("%s+$", "")
    if name == "" or #name > 48 then return false end
    local normalized = normalizeName(name)
    if normalized == "" then return false end
    for _, existing in ipairs(SPECIES_NAMES) do
        if normalizeName(existing) == normalized then return false end
    end
    SPECIES_NAMES[#SPECIES_NAMES + 1] = name
    customSpecies[#customSpecies + 1] = name
    table.insert(normalizedSpecies, { name = name, normalized = normalized })
    table.sort(normalizedSpecies, function(a, b) return #a.normalized > #b.normalized end)
    table.clear(speciesCache)
    speciesRegions[name] = { Florida = false, Japan = false }
    selectedSpecies[name] = true
    UI.createSpeciesButton(name)
    UI.updateFishRegionUI()
    schedulePersistentSave()
    if espEnabled then scanFish() end
    return true
end

UI.profileControlledKeys = {
    distanceUpdateInterval = true, scanBatchSize = true, tracerFPS = true, tracerMaxTargets = true,
    maxTrackedFish = true, maxTrackedBaits = true, maxEspDistance = true,
}
UI.markProfileCustomIfNeeded = function(key)
    if PERFORMANCE_PROFILE == "Custom" then return end
    if not UI.profileControlledKeys[key] then return end
    PERFORMANCE_PROFILE = "Custom"
    if UI.profileButton then
        UI.profileButton.Text = "PROFILE: CUSTOM  ·  CLICK TO CYCLE"
    end
    schedulePersistentSave()
end

UI.refreshSettingButtons = function()
    local query = string.lower((UI.settingsSearchBox and UI.settingsSearchBox.Text) or "")
    for _, definition in ipairs(UI.settingDefinitions) do
        local button = UI.settingButtons[definition.key]
        if button then
            local value = uiSettings[definition.key]
            local text = "  " .. definition.label .. "   ·   " .. definition.format(value)
            if button.Text ~= text then button.Text = text end
            local haystack = string.lower(definition.label .. " " .. definition.key)
            button.Visible = query == "" or string.find(haystack, query, 1, true) ~= nil
        end
    end
end

UI.resetSettingsToDefaults = function()
    local defaults = defaultSavedData().settings
    for key, value in pairs(defaults) do
        if type(value) == "table" then
            uiSettings[key] = {}
        else
            uiSettings[key] = value
        end
    end
    TRACER_FPS = uiSettings.tracerFPS
    PERFORMANCE_PROFILE = "Balanced"
    UI.applyPerformanceProfile("Balanced")
    UI.applyFontChoice()
    UI.applyTextScale()
    UI.applyContrast()
    UI.applySidebarMode()
    UI.applyLabelSettings()
    UI.applyTracerSettings()
    UI.updateVisualToggleButton(UI.highlightToggle, "HIGHLIGHTS", showHighlights)
    UI.updateVisualToggleButton(UI.namesToggle, "NAMES", showNames)
    UI.updateVisualToggleButton(UI.distanceToggle, "DISTANCE", showDistance)
    UI.updateVisualToggleButton(UI.tracerToggle, "TRACERS", tracerEnabled)
    UI.updateVisualToggleButton(UI.baitHighlightToggle, "BAIT HIGHLIGHTS", uiSettings.baitHighlightsOn ~= false)
    UI.updateVisualToggleButton(UI.baitLabelToggle, "BAIT LABELS", uiSettings.baitLabelsOn ~= false)
    UI.applyMapRegionOverride()
    UI.refreshSettingButtons()
    if UI.settingsSearchBox then UI.settingsSearchBox.Text = "" end
    UI.showStatusToast("SETTINGS RESET TO DEFAULTS")
    schedulePersistentSave()
end

UI.settingButtons = {}
for index, definition in ipairs(UI.settingDefinitions) do
    local button = UI.make("TextButton", {
        Name = "Setting_" .. definition.key,
        Size = UDim2.new(1, -4, 0, 34),
        BackgroundColor3 = UI.C.row,
        BorderSizePixel = 0,
        AutoButtonColor = false,
        Font = Enum.Font.GothamSemibold,
        TextColor3 = UI.C.sand,
        TextSize = 10,
        TextXAlignment = Enum.TextXAlignment.Left,
        LayoutOrder = index,
        Text = "  " .. definition.label,
    }, UI.settingsScroll)
    UI.make("UICorner", {CornerRadius=UDim.new(0,5)}, button)
    UI.settingButtons[definition.key] = button
    table.insert(connections, button.Activated:Connect(function()
        if not running then return end
        local values = definition.values
        local current = uiSettings[definition.key]
        local currentIndex = 1
        for valueIndex, value in ipairs(values) do
            if value == current then currentIndex = valueIndex; break end
        end
        local nextValue = values[currentIndex % #values + 1]
        uiSettings[definition.key] = nextValue
        UI.markProfileCustomIfNeeded(definition.key)
        local handler = UI.settingHandlers[definition.key]
        if handler then
            local ok, err = pcall(handler, nextValue)
            if not ok then
                warn("[Reel Panel] Setting '" .. definition.key .. "' failed: " .. tostring(err))
            end
        end
        UI.refreshSettingButtons()
        schedulePersistentSave()
    end))
    table.insert(connections, button.MouseEnter:Connect(function()
        UI.tween(button, 0.12, {BackgroundColor3=UI.C.rowHover})
    end))
    table.insert(connections, button.MouseLeave:Connect(function()
        UI.tween(button, 0.12, {BackgroundColor3=UI.C.row})
    end))
end

UI.refreshSettingButtons()
UI.applyFontChoice()
UI.applyTextScale()
UI.applyContrast()
UI.applySidebarMode()
UI.applyLabelSettings()
UI.applyTracerSettings()
SCAN_BATCH_SIZE = uiSettings.scanBatchSize or SCAN_BATCH_SIZE
DISTANCE_UPDATE_INTERVAL = uiSettings.distanceUpdateInterval or DISTANCE_UPDATE_INTERVAL
if uiSettings.performanceSafeMode then
    SCAN_BATCH_SIZE = math.min(SCAN_BATCH_SIZE, 40)
    DISTANCE_UPDATE_INTERVAL = math.max(DISTANCE_UPDATE_INTERVAL, 3)
end
if UI.mapStatus then UI.mapStatus.Visible = uiSettings.mapShowDetectionStatus ~= false end
if UI.mapRefreshButton then UI.mapRefreshButton.Visible = uiSettings.mapRefreshButton ~= false end

-- Diagnostics page content -----------------------------------------------------
UI.makePageTitle(UI.diagPage, "Diagnostics")
UI.diagText = UI.make("TextLabel", {
    Name = "DiagnosticsText",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(14, 44),
    Size = UDim2.new(1, -28, 0, 240),
    Font = Enum.Font.Code,
    Text = "",
    TextColor3 = UI.C.muted,
    TextSize = 10,
    TextWrapped = true,
    TextXAlignment = Enum.TextXAlignment.Left,
    TextYAlignment = Enum.TextYAlignment.Top,
}, UI.diagPage)
UI.diagRebuildButton = UI.makeRowButton(UI.diagPage, "RebuildIndex", "REBUILD SCAN INDEX", 0, 30)
UI.diagRebuildButton.Position = UDim2.fromOffset(12, 294)
UI.diagRebuildButton.Size = UDim2.new(1, -24, 0, 30)
UI.diagResetRegionsButton = UI.makeRowButton(UI.diagPage, "ResetLearnedRegions", "RESET LEARNED REGIONS", 0, 30)
UI.diagResetRegionsButton.Position = UDim2.fromOffset(12, 330)
UI.diagResetRegionsButton.Size = UDim2.new(1, -24, 0, 30)
UI.diagHint = UI.make("TextLabel", {
    Name = "DiagnosticsHint",
    BackgroundTransparency = 1,
    Position = UDim2.fromOffset(14, 368),
    Size = UDim2.new(1, -28, 0, 80),
    Font = Enum.Font.Gotham,
    Text = "Rebuild scan index re-reads all map, fish and bait hints from Workspace. Reset learned regions restores the built-in Florida/Japan species lists and clears region data learned during play.",
    TextColor3 = UI.C.muted,
    TextSize = 9,
    TextWrapped = true,
    TextXAlignment = Enum.TextXAlignment.Left,
    TextYAlignment = Enum.TextYAlignment.Top,
}, UI.diagPage)
table.insert(connections, UI.diagRebuildButton.Activated:Connect(function()
    if not running then return end
    UI.showStatusToast("REBUILDING SCAN INDEX")
    if UI.scanMapCandidatesOnce then UI.scanMapCandidatesOnce(true) end
end))
table.insert(connections, UI.diagResetRegionsButton.Activated:Connect(function()
    if not running then return end
    UI.resetLearnedRegions()
end))

UI.resetLearnedRegions = function()
    for _, speciesName in ipairs(SPECIES_NAMES) do
        speciesRegions[speciesName] = {
            Florida = DEFAULT_FLORIDA_SPECIES[speciesName] == true,
            Japan = DEFAULT_JAPAN_SPECIES[speciesName] == true,
        }
    end
    schedulePersistentSave()
    if UI.updateFishRegionUI then UI.updateFishRegionUI() end
    UI.showStatusToast("LEARNED REGIONS RESET")
end

UI.updateDiagnostics = function()
    local label = UI.diagText
    if not label or not label.Parent then return end
    local lines = {}
    lines[#lines + 1] = "Reel Panel v" .. VERSION .. "  ·  profile: " .. PERFORMANCE_PROFILE
    lines[#lines + 1] = UI.buildMapStatusText()
    local fishIndexed, baitIndexed = 0, 0
    for _ in pairs(knownFishCandidates) do fishIndexed += 1 end
    for _ in pairs(knownBaitCandidates) do baitIndexed += 1 end
    lines[#lines + 1] = string.format("Map hints cached: %d  ·  detection ready: %s", mapCandidateCount, UI.mapDetectionReady and "yes" or "no")
    lines[#lines + 1] = string.format("Fish index: %d  ·  tracked: %d / %d", fishIndexed, trackedCount, UI.effectiveFishCap())
    lines[#lines + 1] = string.format("Bait index: %d  ·  tracked: %d / %d", baitIndexed, trackedBaitCount, UI.effectiveBaitCap())
    lines[#lines + 1] = string.format("Tracers: %s  ·  active: %d  ·  cap: %d  ·  %d FPS", tracerEnabled and "ON" or "OFF", UI.activeTracerCount or 0, UI.computeTracerCap(), TRACER_FPS)
    lines[#lines + 1] = string.format("Scan batch: %d  ·  distance refresh: %.2fs  ·  label interval: %.2fs", SCAN_BATCH_SIZE, DISTANCE_UPDATE_INTERVAL, uiSettings.labelUpdateInterval or 0.5)
    lines[#lines + 1] = string.format("Connections: %d  ·  storage: %s", #connections + #workspaceConnections, FILE_STORAGE_AVAILABLE and "file" or "memory")
    if UI.measuredFps then
        lines[#lines + 1] = string.format("Measured client FPS: %d", math.floor(UI.measuredFps + 0.5))
    else
        lines[#lines + 1] = "Measured client FPS: sampling..."
    end
    local lastScan = UI.lastRescanAt and string.format("%.1fs ago", os.clock() - UI.lastRescanAt) or "not recorded"
    lines[#lines + 1] = "Last manual rescan: " .. lastScan
    label.Text = table.concat(lines, "\n")
end

-- Periodic status refresh (1 Hz, only for the page that is visible)
task.spawn(function()
    while running do
        task.wait(1)
        if running then
            if UI.currentPage == "Overview" and UI.updateOverviewStats then
                UI.updateOverviewStats()
            elseif UI.currentPage == "Diagnostics" and UI.updateDiagnostics then
                UI.updateDiagnostics()
            end
        end
    end
end)

-- Fixed Dark/White Granite GUI theme -----------------------------------------
-- Map detection still controls regional filters and optional ESP/tracer colors,
-- but it never changes the interface palette.
UI.detectedMapTheme = "Unknown"
UI.detectedMapSource = nil
UI.mapUnknownStreak = 0

UI.buildMapStatusText = function()
    local overrideText = uiSettings.mapRegionOverride ~= "Auto" and (" · Override: " .. uiSettings.mapRegionOverride) or ""
    local theme = UI.detectedMapTheme
    if theme == "Japan" or theme == "Florida" then
        local sourceText = UI.detectedMapSource and (" · " .. UI.detectedMapSource) or ""
        local unconfirmed = (UI.mapUnknownStreak or 0) > 0 and " · unconfirmed" or ""
        return "Detected map: " .. theme .. sourceText .. unconfirmed .. overrideText
    end
    return "Detected map: Unknown · " .. tostring(mapCandidateCount) .. " hint(s) cached" .. overrideText
end

UI.refreshMapStatus = function()
    if UI.mapStatus then
        local text = UI.buildMapStatusText()
        if UI.mapStatus.Text ~= text then UI.mapStatus.Text = text end
        UI.mapStatus.Visible = uiSettings.mapShowDetectionStatus ~= false
    end
    if UI.themeModeHint then
        local theme = UI.detectedMapTheme
        local detectedLabel = (theme == "Japan" or theme == "Florida") and theme or "Unknown"
        local hintText = string.format("Dark / white granite interface · Map detected: %s · interface stays monochrome.", detectedLabel)
        if UI.themeModeHint.Text ~= hintText then UI.themeModeHint.Text = hintText end
    end
    if UI.updateOverviewStats then UI.updateOverviewStats() end
end

UI.showStatusToast = function(text)
    if uiSettings.showStatusNotifications == false then return end
    if not UI.main or not UI.main.Visible then return end
    if UI.mapToast and UI.mapToast.Parent then
        UI.mapToast:Destroy()
    end
    local toast = Instance.new("TextLabel")
    toast.Name = "ReelPanel_StatusToast"
    toast.AnchorPoint = Vector2.new(0.5, 0)
    toast.Position = UDim2.new(0.5, 0, 0, 8)
    toast.Size = UDim2.fromOffset(280, 28)
    toast.BackgroundColor3 = Color3.fromRGB(35, 39, 43)
    toast.BackgroundTransparency = 0.08
    toast.BorderSizePixel = 0
    toast.Font = Enum.Font.GothamSemibold
    toast.Text = text
    toast.TextColor3 = Color3.fromRGB(245, 245, 245)
    toast.TextSize = 10
    toast.ZIndex = 30
    toast.Parent = UI.main
    local corner = Instance.new("UICorner")
    corner.CornerRadius = UDim.new(0, 7)
    corner.Parent = toast
    UI.mapToast = toast
    task.delay(2.4, function()
        if UI.mapToast == toast and toast.Parent then
            toast:Destroy()
        end
    end)
end

UI.updateMapOverrideButton = function()
    if not UI.mapOverrideButton then return end
    local override = uiSettings.mapRegionOverride
    local label = override == "Auto" and "MAP FILTER: AUTO" or ("MAP FILTER: " .. string.upper(override))
    UI.mapOverrideButton.Text = label .. "  ·  CLICK TO CYCLE"
end

UI.applyMapRegionOverride = function()
    -- Re-learning uses only real map evidence on the fish or its ancestors;
    -- the override never feeds species region data.
    for instance, speciesName in pairs(knownFishCandidates) do
        if instance and instance.Parent then rememberSpeciesRegion(instance, speciesName, true) end
    end
    if uiSettings.autoMapFilter and not uiSettings.mapKeepManualFilter then
        local override = uiSettings.mapRegionOverride
        if override == "Florida" or override == "Japan" then
            activeFishRegion = override
        elseif UI.detectedMapTheme == "Japan" or UI.detectedMapTheme == "Florida" then
            activeFishRegion = UI.detectedMapTheme
        end
    end
    UI.updateMapOverrideButton()
    if UI.updateFishRegionUI then UI.updateFishRegionUI() end
    UI.refreshMapStatus()
end

-- Map detection changes colours, toasts and regional filters. Missing evidence
-- never overwrites a confirmed map until three consecutive checks return no
-- reliable hint, so a temporarily streamed-out map object cannot cause flapping.
applyMapTheme = function(themeName, source)
    local isKnown = themeName == "Japan" or themeName == "Florida"

    if not isKnown then
        UI.mapUnknownStreak = (UI.mapUnknownStreak or 0) + 1
        local current = UI.detectedMapTheme
        if current == "Japan" or current == "Florida" then
            if UI.mapUnknownStreak >= 3 then
                UI.detectedMapTheme = "Unknown"
                UI.detectedMapSource = nil
            end
            UI.refreshMapStatus()
            return false
        end
        if current ~= "Unknown" then
            UI.detectedMapTheme = "Unknown"
            UI.detectedMapSource = nil
        end
        UI.refreshMapStatus()
        return false
    end

    UI.mapUnknownStreak = 0
    local previousTheme = UI.detectedMapTheme
    local unchanged = previousTheme == themeName and UI.detectedMapSource == source
    UI.detectedMapTheme = themeName
    UI.detectedMapSource = source

    if unchanged then
        UI.refreshMapStatus()
        return true
    end

    if (previousTheme == "Japan" or previousTheme == "Florida") and previousTheme ~= themeName then
        if uiSettings.mapToastNotifications then
            UI.showStatusToast("MAP DETECTED  ·  " .. string.upper(themeName))
        end
    end
    japanThemeActive = themeName == "Japan"

    if UI.mapDetectionReady and uiSettings.autoMapFilter and uiSettings.mapAutoSelectOnDetection and not uiSettings.mapKeepManualFilter then
        local override = uiSettings.mapRegionOverride
        local targetRegion = (override == "Florida" or override == "Japan") and override or themeName
        if activeFishRegion ~= targetRegion then
            activeFishRegion = targetRegion
            if UI.updateFishRegionUI then UI.updateFishRegionUI() end
            schedulePersistentSave()
        end
    end
    UI.refreshMapStatus()
    UI.headerTitle.Text = "Reel Panel  ·  Dark Granite  ·  v" .. VERSION

    -- Colour presets stay in control; the map only changes the base tint.
    UI.applyFishColors()
    for _, entry in pairs(tracked) do
        if entry.label then
            entry.label.TextColor3 = themeName == "Japan" and Color3.fromRGB(255, 223, 240) or Color3.fromRGB(225, 245, 255)
        end
    end
    updateTracerPalette()
    return true
end

UI.refreshESPVisualState = function()
    for _, entry in pairs(tracked) do
        local inRange = entry.inRange ~= false
        if entry.highlight then
            entry.highlight.Enabled = showHighlights and inRange
        end
        if entry.billboard then
            entry.billboard.Enabled = showNames and inRange
        end
        UI.applyFishLabelText(entry)
    end
    for _, entry in pairs(trackedBaits) do
        local inRange = entry.lastDistance ~= -1
        if entry.highlight then
            entry.highlight.Enabled = showHighlights and uiSettings.baitHighlightsOn ~= false and inRange
        end
        if entry.billboard then
            entry.billboard.Enabled = showNames and uiSettings.baitLabelsOn ~= false and inRange
        end
        if entry.label then
            local wantedText = UI.composeBaitLabel(entry, entry.lastDistance)
            if entry.lastLabelText ~= wantedText then
                entry.label.Text = wantedText
                entry.lastLabelText = wantedText
            end
        end
    end
end

UI.updateVisualToggleButton = function(button, label, enabled)
    button.Text = label .. (enabled and ": ON" or ": OFF")
    button:SetAttribute("VisualEnabled", enabled == true)
    button.BackgroundColor3 = enabled and UI.C.teal or UI.C.row
    button.TextColor3 = enabled and UI.C.panel or UI.C.sand
end

UI.setHighlightsEnabled = function(enabled)
    showHighlights = enabled
    UI.updateVisualToggleButton(UI.highlightToggle, "HIGHLIGHTS", enabled)
    UI.refreshESPVisualState()
    schedulePersistentSave()
end

UI.setNamesEnabled = function(enabled)
    showNames = enabled
    UI.updateVisualToggleButton(UI.namesToggle, "NAMES", enabled)
    UI.refreshESPVisualState()
    schedulePersistentSave()
end

UI.setDistanceEnabled = function(enabled)
    showDistance = enabled
    UI.updateVisualToggleButton(UI.distanceToggle, "DISTANCE", enabled)
    UI.refreshESPVisualState()
    schedulePersistentSave()
end

UI.setTracerEnabled = function(enabled)
    tracerEnabled = enabled
    UI.updateVisualToggleButton(UI.tracerToggle, "TRACERS", enabled)
    if enabled then
        if espEnabled then startTracerUpdater() end
    else
        stopTracerUpdater()
        for _, entry in pairs(tracked) do destroyTracer(entry) end
    end
    schedulePersistentSave()
end

table.insert(connections, UI.highlightToggle.Activated:Connect(function()
    UI.setHighlightsEnabled(not showHighlights)
end))
table.insert(connections, UI.namesToggle.Activated:Connect(function()
    UI.setNamesEnabled(not showNames)
end))
table.insert(connections, UI.distanceToggle.Activated:Connect(function()
    UI.setDistanceEnabled(not showDistance)
end))
table.insert(connections, UI.tracerToggle.Activated:Connect(function()
    UI.setTracerEnabled(not tracerEnabled)
end))

UI.rangeSteps = {500, 1000, 1500, 2500, 4000, 6000, 7500, 10000}
UI.updateRangeButton = function()
    UI.rangeButton.Text = string.format("ESP RANGE: %d STUDS  ·  CLICK TO CYCLE", MAX_ESP_DISTANCE)
end
UI.setEspRange = function(value)
    MAX_ESP_DISTANCE = math.clamp(math.floor((tonumber(value) or 1500) / 50 + 0.5) * 50, 100, 10000)
    for _, entry in pairs(tracked) do
        if entry.billboard then entry.billboard.MaxDistance = MAX_ESP_DISTANCE end
    end
    for _, entry in pairs(trackedBaits) do
        if entry.billboard then entry.billboard.MaxDistance = math.min(MAX_ESP_DISTANCE, uiSettings.baitMaxDistance or MAX_ESP_DISTANCE) end
    end
    UI.updateRangeButton()
    UI.markProfileCustomIfNeeded("maxEspDistance")
    if espEnabled then updateDistances() end
    if baitEspEnabled then updateBaitDistances() end
    schedulePersistentSave()
end
table.insert(connections, UI.rangeButton.Activated:Connect(function()
    local nextValue = UI.rangeSteps[1]
    for index, value in ipairs(UI.rangeSteps) do
        if MAX_ESP_DISTANCE < value then
            nextValue = value
            break
        end
        if index == #UI.rangeSteps then nextValue = UI.rangeSteps[1] end
    end
    UI.setEspRange(nextValue)
end))
UI.updateRangeButton()

UI.profileOrder = { "Ultra Low", "Low", "Balanced", "High", "Custom" }
UI.profileSettings = {
    ["Ultra Low"] = {
        distanceUpdateInterval = 5, scanBatchSize = 40, tracerFPS = 8, tracerMaxTargets = 8,
        maxTrackedFish = 100, maxTrackedBaits = 50, maxEspDistance = 1000,
        tracerThickness = 1, tracerGradient = false, tracerPulse = false, fishLabelFade = false,
    },
    ["Low"] = {
        distanceUpdateInterval = 3.5, scanBatchSize = 80, tracerFPS = 12, tracerMaxTargets = 20,
        maxTrackedFish = 200, maxTrackedBaits = 75, maxEspDistance = 1500,
        tracerThickness = 2, tracerGradient = false, tracerPulse = false, fishLabelFade = false,
    },
    ["Balanced"] = {
        distanceUpdateInterval = 2.25, scanBatchSize = 120, tracerFPS = 20, tracerMaxTargets = 40,
        maxTrackedFish = 400, maxTrackedBaits = 150, maxEspDistance = 1500, tracerThickness = 2,
    },
    ["High"] = {
        distanceUpdateInterval = 1.25, scanBatchSize = 200, tracerFPS = 30, tracerMaxTargets = 80,
        maxTrackedFish = 800, maxTrackedBaits = 300, maxEspDistance = 2500, tracerThickness = 3,
    },
}

-- Profiles write real values into uiSettings; editing a profile-controlled
-- setting later switches the profile label to Custom instead of lying.
UI.applyPerformanceProfile = function(name)
    if name ~= "Custom" then
        local settings = UI.profileSettings[name]
        if not settings then
            name = "Balanced"
            settings = UI.profileSettings[name]
        end
        for key, value in pairs(settings) do
            if key == "maxEspDistance" then
                MAX_ESP_DISTANCE = value
            else
                uiSettings[key] = value
            end
        end
    end
    PERFORMANCE_PROFILE = name
    TRACER_FPS = uiSettings.tracerFPS
    SCAN_BATCH_SIZE = uiSettings.scanBatchSize
    DISTANCE_UPDATE_INTERVAL = uiSettings.distanceUpdateInterval
    if uiSettings.performanceSafeMode then
        SCAN_BATCH_SIZE = math.min(SCAN_BATCH_SIZE, 40)
        DISTANCE_UPDATE_INTERVAL = math.max(DISTANCE_UPDATE_INTERVAL, 3)
    end
    UI.profileButton.Text = string.format("PROFILE: %s  ·  CLICK TO CYCLE", string.upper(name))
    if UI.updateRangeButton then UI.updateRangeButton() end
    for _, entry in pairs(tracked) do
        if entry.billboard then entry.billboard.MaxDistance = MAX_ESP_DISTANCE end
    end
    for _, entry in pairs(trackedBaits) do
        if entry.billboard then entry.billboard.MaxDistance = math.min(MAX_ESP_DISTANCE, uiSettings.baitMaxDistance or MAX_ESP_DISTANCE) end
    end
    UI.applyLabelSettings()
    UI.applyTracerSettings()
    if UI.refreshSettingButtons then UI.refreshSettingButtons() end
    if espEnabled then
        UI.enforceFishLimits()
        updateDistances()
    end
    if baitEspEnabled then
        UI.enforceBaitLimits()
        updateBaitDistances()
    end
    if tracerEnabled and espEnabled then startTracerUpdater() end
    schedulePersistentSave()
end

table.insert(connections, UI.profileButton.Activated:Connect(function()
    if not running then return end
    local current = table.find(UI.profileOrder, PERFORMANCE_PROFILE) or 3
    local nextIndex = current % #UI.profileOrder + 1
    UI.applyPerformanceProfile(UI.profileOrder[nextIndex])
end))
do
    local savedRange = MAX_ESP_DISTANCE
    UI.applyPerformanceProfile(PERFORMANCE_PROFILE)
    if type(savedData.version) ~= "number" or savedData.version < SAVE_VERSION then
        -- v1.9.x profiles never controlled ESP range; keep the user's saved value.
        MAX_ESP_DISTANCE = savedRange
        UI.updateRangeButton()
        for _, entry in pairs(tracked) do
            if entry.billboard then entry.billboard.MaxDistance = MAX_ESP_DISTANCE end
        end
    end
end

UI.updateVisualToggleButton(UI.highlightToggle, "HIGHLIGHTS", showHighlights)
UI.updateVisualToggleButton(UI.namesToggle, "NAMES", showNames)
UI.updateVisualToggleButton(UI.distanceToggle, "DISTANCE", showDistance)
UI.updateVisualToggleButton(UI.tracerToggle, "TRACERS", tracerEnabled)

UI.updateTracerOriginButton = function()
    UI.tracerOriginButton.Text = "TRACER ORIGIN: " .. string.upper(TRACER_ORIGIN) .. "  ·  CLICK TO SWITCH"
end
table.insert(connections, UI.tracerOriginButton.Activated:Connect(function()
    TRACER_ORIGIN = TRACER_ORIGIN == "Bottom" and "Center" or "Bottom"
    UI.updateTracerOriginButton()
    schedulePersistentSave()
end))
UI.updateTracerOriginButton()

UI.scanMapCandidatesOnce = function(force)
    if mapScanFinished and not force then return end
    mapScanGeneration += 1
    local thisMapScan = mapScanGeneration
    if mapScanFinished and force then
        table.clear(mapCandidates)
        mapCandidateCount = 0
    end
    mapScanFinished = true
    UI.mapDetectionReady = false
    if UI.mapStatus then UI.mapStatus.Text = "Map detection: scanning map containers..." end
    task.spawn(function()
        local stack = {}
        local roots = Workspace:GetChildren()
        local discoveredSpecies = {}
        for index = #roots, 1, -1 do
            stack[#stack + 1] = roots[index]
        end
        local visited = 0
        while #stack > 0 and running and thisMapScan == mapScanGeneration do
            local instance = stack[#stack]
            stack[#stack] = nil
            if instance.Parent then
                registerMapCandidate(instance)
                if instance:IsA("Model") or instance:IsA("BasePart") then
                    local foundSpecies = getFishSpecies(instance.Name)
                    if not foundSpecies and instance:IsA("Model") then
                        foundSpecies = getFishSpecies(getExplicitSpeciesName(instance))
                    end
                    if foundSpecies then
                        local candidate = instance
                        if instance:IsA("BasePart") then
                            candidate = getFishModelAncestor(instance) or instance
                        end
                        local candidateSpecies = resolveFishSpecies(candidate) or foundSpecies
                        knownFishCandidates[candidate] = candidateSpecies
                        discoveredSpecies[candidate] = candidateSpecies
                    end

                    local foundBait = resolveBaitType(instance)
                    if foundBait then
                        local candidate = instance
                        if instance:IsA("BasePart") then
                            candidate = getBaitModelAncestor(instance) or instance
                        end
                        knownBaitCandidates[candidate] = foundBait
                    end
                end
                local children = instance:GetChildren()
                for index = #children, 1, -1 do
                    stack[#stack + 1] = children[index]
                end
                visited += 1
                if visited % 120 == 0 then task.wait() end
            end
        end
        if running and thisMapScan == mapScanGeneration then
            candidateIndexReady = true
            local detectedTheme, detectedSource = detectActiveMapThemeWithSource()
            UI.mapDetectionReady = true
            applyMapTheme(detectedTheme, detectedSource)
            UI.updateMapOverrideButton()
            UI.refreshMapStatus()
            local regionChanged = false
            for instance, speciesName in pairs(discoveredSpecies) do
                if instance and instance.Parent then
                    if rememberSpeciesRegion(instance, speciesName, true) then
                        regionChanged = true
                    end
                end
            end
            if regionChanged then
                UI.updateFishRegionUI()
            end
            if espEnabled then
                scanFish()
            end
            if baitEspEnabled then
                scanBaits()
            end
            if status and status.Parent and not espEnabled then
                if detectedTheme then
                    status.Text = string.format("%s map detected · %d fish species available.", detectedTheme, #SPECIES_NAMES)
                else
                    status.Text = string.format("Map unknown · %d map candidates checked. Use region override if needed.", mapCandidateCount)
                end
            end
        end
    end)
end

-- Check only cached map roots every four seconds. This is cheap even on low-end PCs.
task.spawn(function()
    while running do
        task.wait(4)
        if running and applyMapTheme then
            local detected, source = detectActiveMapThemeWithSource()
            applyMapTheme(detected, source)
        end
    end
end)

-- Workspace/Player attributes can carry the active map name without a named model.
for _, attributeName in ipairs(MAP_ATTRIBUTE_KEYS) do
    table.insert(connections, Workspace:GetAttributeChangedSignal(attributeName):Connect(queueMapThemeRefresh))
    table.insert(connections, LocalPlayer:GetAttributeChangedSignal(attributeName):Connect(queueMapThemeRefresh))
end
UI.characterConnections = {}
local function watchCharacterMapAttributes(character, isRespawn)
    if not character then return end
    for _, connection in ipairs(UI.characterConnections) do
        pcall(function() connection:Disconnect() end)
    end
    table.clear(UI.characterConnections)
    for _, attributeName in ipairs(MAP_ATTRIBUTE_KEYS) do
        UI.characterConnections[#UI.characterConnections + 1] = character:GetAttributeChangedSignal(attributeName):Connect(queueMapThemeRefresh)
    end
    if isRespawn then
        UI.mapUnknownStreak = 0
        queueMapThemeRefresh()
        if running then
            if uiSettings.keepPanelOpenOnRespawn == false and UI.main and UI.main.Visible and UI.setPanelVisible then
                UI.setPanelVisible(false)
            end
            if uiSettings.rescanAfterRespawn then
                task.defer(function()
                    if not running then return end
                    if espEnabled then scanFish() end
                    if baitEspEnabled then scanBaits() end
                end)
            end
        end
    end
end
if LocalPlayer.Character then watchCharacterMapAttributes(LocalPlayer.Character, false) end
table.insert(connections, LocalPlayer.CharacterAdded:Connect(function(character)
    watchCharacterMapAttributes(character, true)
end))

-- Navigation and panel animations -------------------------------------------
UI.applyGraniteSkin()
UI.showPage("Overview")
connectWorkspaceEvents() -- event-only fish/bait/map-root monitoring
UI.scanMapCandidatesOnce()
UI.refreshMapStatus()
UI.updateMapOverrideButton()
UI.refreshSettingButtons()
UI.updateOverviewStats()
UI.bodyExpanded = true
UI.panelVisibilityGeneration = 0
UI.setPanelVisible = function(visible)
    UI.panelVisibilityGeneration += 1
    local thisTransition = UI.panelVisibilityGeneration
    if visible then
        UI.main.Visible = true
        UI.main.Position = UI.main.Position + UDim2.fromOffset(0, 8)
        UI.main.BackgroundTransparency = 1
        UI.tween(UI.main, 0.22, {
            Position = UI.main.Position - UDim2.fromOffset(0, 8),
            BackgroundTransparency = uiSettings.panelTransparency,
        })
    else
        local target = UI.main.Position + UDim2.fromOffset(0, 8)
        UI.tween(UI.main, 0.18, { Position = target, BackgroundTransparency = 1 })
        task.delay(0.19, function()
            if UI.main.Parent and UI.panelVisibilityGeneration == thisTransition then
                UI.main.Visible = false
            end
        end)
    end
end

-- Real measured client render rate for the overview/diagnostics readouts.
do
    local frames = 0
    local timer = os.clock()
    UI.measuredFps = nil
    table.insert(connections, RunService.RenderStepped:Connect(function()
        frames += 1
        local now = os.clock()
        if now - timer >= 1 then
            UI.measuredFps = frames / (now - timer)
            frames = 0
            timer = now
        end
    end))
end

table.insert(connections, UI.minimizeButton.Activated:Connect(function()
    UI.bodyExpanded = not UI.bodyExpanded
    if UI.bodyExpanded then
        UI.body.Visible = true
        UI.main.Size = UDim2.fromOffset(700, 42)
        UI.tween(UI.main, 0.24, { Size = UDim2.fromOffset(700, 620) })
        UI.minimizeButton.Text = "–"
    else
        UI.tween(UI.main, 0.24, { Size = UDim2.fromOffset(700, 42) })
        UI.minimizeButton.Text = "+"
        task.delay(0.25, function()
            if not UI.bodyExpanded and UI.body.Parent then
                UI.body.Visible = false
            end
        end)
    end
end))
table.insert(connections, UI.hideButton.Activated:Connect(function()
    UI.setPanelVisible(false)
end))
table.insert(connections, UserInputService.InputBegan:Connect(function(input, gameProcessed)
    if not gameProcessed and input.KeyCode == Enum.KeyCode.RightShift then
        UI.setPanelVisible(not UI.main.Visible)
    end
end))

-- Header drag supports mouse and touch, with viewport clamping.
do
    local dragging = false
    local dragStart
    local startPosition
    local activeInput
    table.insert(connections, UI.header.InputBegan:Connect(function(input)
        if input.UserInputType == Enum.UserInputType.MouseButton1
            or input.UserInputType == Enum.UserInputType.Touch then
            dragging = true
            dragStart = input.Position
            startPosition = UI.main.Position
            activeInput = input
        end
    end))
    table.insert(connections, UI.header.InputEnded:Connect(function(input)
        if input == activeInput then
            dragging = false
            activeInput = nil
        end
    end))
    table.insert(connections, UserInputService.InputChanged:Connect(function(input)
        if dragging and (input.UserInputType == Enum.UserInputType.MouseMovement
            or input.UserInputType == Enum.UserInputType.Touch) then
            local delta = input.Position - dragStart
            local camera = Workspace.CurrentCamera
            local viewport = camera and camera.ViewportSize or Vector2.new(1280, 720)
            local maxX = math.max(20, viewport.X - UI.main.AbsoluteSize.X - 20)
            local maxY = math.max(20, viewport.Y - UI.main.AbsoluteSize.Y - 20)
            local newX = math.clamp(startPosition.X.Offset + delta.X, 20, maxX)
            local newY = math.clamp(startPosition.Y.Offset + delta.Y, 20, maxY)
            UI.main.Position = UDim2.fromOffset(newX, newY)
        end
    end))
end

-- Small entrance animation.
UI.main.Size = UDim2.fromOffset(680, 600)
UI.main.BackgroundTransparency = 1
UI.tween(UI.main, 0.30, { Size = UDim2.fromOffset(700, 620), BackgroundTransparency = uiSettings.panelTransparency })

UI.setESP = function(enabled)
    espEnabled = enabled
    schedulePersistentSave()
    UI.espButton.Text = enabled and "FISH ESP: ON" or "FISH ESP: OFF"
    UI.espButton.BackgroundColor3 = enabled and UI.C.teal or UI.C.rowHover

    if enabled then
        if #workspaceConnections == 0 then
            connectWorkspaceEvents()
        end
        status.Text = "ESP active. Checking nearby fish..."
        scanFish()
        startDistanceUpdater()
        if tracerEnabled then
            startTracerUpdater()
        end
    else
        stopTracerUpdater()
        scanGeneration = scanGeneration + 1
        if not baitEspEnabled then
            updaterGeneration = updaterGeneration + 1
        end
        clearAllESP()
        status.Text = string.format("ESP is off. %d fish species available.", #SPECIES_NAMES)
    end
    updateStatus()
    updateBaitStatus()
end


-- The v1.3.1 low-lag build was missing this connection. Without it,
-- the button rendered normally but clicking it never called setESP().
table.insert(connections, UI.espButton.Activated:Connect(function()
    if running then
        UI.setESP(not espEnabled)
    end
end))

if savedEspEnabled then
    task.defer(function()
        if running then
            UI.setESP(true)
        end
    end)
end

if savedBaitEspEnabled then
    task.defer(function()
        if running then
            UI.setBaitESP(true)
        end
    end)
end

-- Clear-water visual preset --------------------------------------------------
-- The game may recreate or overwrite post-processing while underwater, so the
-- preset reapplies a small set of client visual properties while enabled.
-- Original values are captured once and restored when disabled/unloaded.
UI.clearWaterEnabled = false
UI.savedVisualProperties = {}
UI.clearWaterConnections = {}

UI.saveAndSet = function(object, property, value)
    if not object then
        return
    end
    local saved = UI.savedVisualProperties[object]
    if not saved then
        saved = {}
        UI.savedVisualProperties[object] = saved
    end
    if saved[property] == nil then
        local ok, oldValue = pcall(function()
            return object[property]
        end)
        if ok then
            saved[property] = oldValue
        end
    end
    pcall(function()
        object[property] = value
    end)
end

UI.applyClearEffect = function(effect)
    if effect:IsA("Atmosphere") then
        -- Remove atmospheric scattering and haze instead of compensating with brightness.
        UI.saveAndSet(effect, "Density", 0)
        UI.saveAndSet(effect, "Haze", 0)
        UI.saveAndSet(effect, "Glare", 0)
        UI.saveAndSet(effect, "Offset", 0)
        UI.saveAndSet(effect, "Color", Color3.new(1, 1, 1))
        UI.saveAndSet(effect, "Decay", Color3.new(1, 1, 1))
    elseif effect:IsA("PostEffect") then
        -- Includes Blur, DepthOfField, ColorCorrection, SunRays, Bloom and ColorGrading.
        UI.saveAndSet(effect, "Enabled", false)
    end
end

-- Some experiences add a fullscreen ScreenGui/Frame for the underwater tint.
-- Only hide objects whose own names clearly identify them as water overlays;
-- ordinary game HUD elements are left alone.
UI.WATER_OVERLAY_TOKENS = {
    "underwater", "wateroverlay", "water_overlay", "waterblur",
    "water_blur", "waterfilter", "water_filter", "caustic", "murkywater",
}

UI.isNamedWaterOverlay = function(object)
    local objectName = string.lower(tostring(object.Name or "")):gsub("[^%w]", "")
    for _, token in ipairs(UI.WATER_OVERLAY_TOKENS) do
        local normalizedToken = token:gsub("[^%w]", "")
        if objectName:find(normalizedToken, 1, true) then
            return true
        end
    end
    return false
end

UI.applyWaterGuiOverlay = function(object)
    if not object or not UI.isNamedWaterOverlay(object) then
        return
    end
    if object:IsA("ScreenGui") then
        UI.saveAndSet(object, "Enabled", false)
    elseif object:IsA("GuiObject") then
        UI.saveAndSet(object, "Visible", false)
    end
end

UI.applyClearWaterVisuals = function()
    -- Disable legacy distance fog without raising scene brightness/exposure.
    UI.saveAndSet(Lighting, "FogStart", 0)
    UI.saveAndSet(Lighting, "FogEnd", 1000000)
    UI.saveAndSet(Lighting, "FogColor", Color3.new(1, 1, 1))

    local terrain = Workspace:FindFirstChildOfClass("Terrain") or Workspace.Terrain
    if terrain then
        -- Roblox documents 1 as fully transparent. White removes most of the
        -- default teal tint; zero reflectance avoids a reflective surface veil.
        UI.saveAndSet(terrain, "WaterTransparency", 1)
        UI.saveAndSet(terrain, "WaterReflectance", 0)
        UI.saveAndSet(terrain, "WaterColor", Color3.new(1, 1, 1))
        UI.saveAndSet(terrain, "WaterWaveSize", 0)
        UI.saveAndSet(terrain, "WaterWaveSpeed", 0)
    end

    for _, effect in ipairs(Lighting:GetDescendants()) do
        UI.applyClearEffect(effect)
    end
    local camera = Workspace.CurrentCamera
    if camera then
        for _, effect in ipairs(camera:GetDescendants()) do
            UI.applyClearEffect(effect)
        end
    end
end

UI.disconnectClearWaterWatchers = function()
    for _, connection in ipairs(UI.clearWaterConnections) do
        pcall(function() connection:Disconnect() end)
    end
    table.clear(UI.clearWaterConnections)
end

UI.restoreClearWater = function()
    UI.disconnectClearWaterWatchers()
    for object, properties in pairs(UI.savedVisualProperties) do
        if object and object.Parent then
            for property, value in pairs(properties) do
                pcall(function()
                    object[property] = value
                end)
            end
        end
    end
    table.clear(UI.savedVisualProperties)
end

UI.setClearWater = function(enabled)
    UI.clearWaterEnabled = enabled
    savedClearWaterEnabled = enabled
    schedulePersistentSave()
    if enabled then
        UI.applyClearWaterVisuals()

        UI.clearWaterConnections[#UI.clearWaterConnections + 1] = Lighting.DescendantAdded:Connect(function(effect)
            if UI.clearWaterEnabled then
                UI.applyClearEffect(effect)
            end
        end)

        local watchedCameras = {}
        local function watchCamera(camera)
            if not camera or watchedCameras[camera] then
                return
            end
            watchedCameras[camera] = true
            UI.clearWaterConnections[#UI.clearWaterConnections + 1] = camera.DescendantAdded:Connect(function(effect)
                if UI.clearWaterEnabled then
                    UI.applyClearEffect(effect)
                end
            end)
            for _, effect in ipairs(camera:GetDescendants()) do
                UI.applyClearEffect(effect)
            end
        end
        watchCamera(Workspace.CurrentCamera)
        UI.clearWaterConnections[#UI.clearWaterConnections + 1] = Workspace:GetPropertyChangedSignal("CurrentCamera"):Connect(function()
            if UI.clearWaterEnabled then
                watchCamera(Workspace.CurrentCamera)
            end
        end)

        -- Look for a game-created underwater ScreenGui/Frame by explicit name.
        -- Watch additions too, because some games create the overlay only after diving.
        local watchedPlayerGuis = {}
        local function watchPlayerGui(playerGui)
            if not playerGui or watchedPlayerGuis[playerGui] then
                return
            end
            watchedPlayerGuis[playerGui] = true
            for _, object in ipairs(playerGui:GetDescendants()) do
                UI.applyWaterGuiOverlay(object)
            end
            UI.clearWaterConnections[#UI.clearWaterConnections + 1] = playerGui.DescendantAdded:Connect(function(object)
                if UI.clearWaterEnabled then
                    UI.applyWaterGuiOverlay(object)
                end
            end)
        end
        watchPlayerGui(LocalPlayer:FindFirstChildOfClass("PlayerGui"))
        UI.clearWaterConnections[#UI.clearWaterConnections + 1] = LocalPlayer.ChildAdded:Connect(function(child)
            if UI.clearWaterEnabled and child:IsA("PlayerGui") then
                watchPlayerGui(child)
            end
        end)

        -- Initial application plus DescendantAdded/CurrentCamera watchers is
        -- enough. Do not rescan all Lighting and Camera descendants on a timer:
        -- that recurring work was unnecessary on low-end machines.
        UI.clearWaterButton.Text = "CLEAR WATER: ON"
        UI.clearWaterButton.BackgroundColor3 = UI.C.teal
        UI.visualStatus.Text = "Clear Water: Terrain water set fully transparent; named underwater overlays and post effects disabled. No brightness boost."
    else
        UI.restoreClearWater()
        UI.clearWaterButton.Text = "CLEAR WATER: OFF"
        UI.clearWaterButton.BackgroundColor3 = UI.C.row
        UI.visualStatus.Text = "Original water, lighting, camera effects and named overlays restored."
    end
end

table.insert(connections, UI.clearWaterButton.Activated:Connect(function()
    if running then
        UI.setClearWater(not UI.clearWaterEnabled)
    end
end))

if savedClearWaterEnabled then
    task.defer(function()
        if running then
            UI.setClearWater(true)
        end
    end)
end

-- Auto Reel intentionally removed in v1.5.5.

UI.unload = function()
    if not running then
        return
    end
    -- Flush the latest filters, custom species, regional membership, and visual preference.
    saveGeneration += 1
    local savedOk, savedError = savePersistentDataNow()
    if not savedOk and FILE_STORAGE_AVAILABLE then
        warn("[Reel Panel] Final save failed: " .. tostring(savedError))
    end
    running = false
    espEnabled = false
    baitEspEnabled = false
    baitScanGeneration += 1
    scanGeneration = scanGeneration + 1
    updaterGeneration = updaterGeneration + 1
    mapScanGeneration += 1
    if UI.clearWaterEnabled then
        UI.clearWaterEnabled = false
        if uiSettings.restoreVisualsOnUnload ~= false then
            pcall(UI.restoreClearWater)
        else
            pcall(UI.disconnectClearWaterWatchers)
            table.clear(UI.savedVisualProperties)
        end
    end
    disconnectWorkspaceEvents()
    stopTracerUpdater()
    clearAllESP()
    clearAllBaitESP()
    table.clear(knownFishCandidates)
    table.clear(knownBaitCandidates)
    table.clear(mapCandidates)
    mapCandidateCount = 0
    table.clear(tracerCandidates)
    if UI.tracerOrder then table.clear(UI.tracerOrder) end
    if tracerGui then
        pcall(function() tracerGui:Destroy() end)
        tracerGui = nil
        tracerLayer = nil
    end
    for _, connection in ipairs(UI.characterConnections or {}) do
        pcall(function() connection:Disconnect() end)
    end
    if UI.characterConnections then table.clear(UI.characterConnections) end
    UI.viewportConnection = nil
    for _, connection in ipairs(connections) do
        pcall(function() connection:Disconnect() end)
    end
    table.clear(connections)
    if gui then
        pcall(function() gui:Destroy() end)
        gui = nil
    end
    if getgenv then
        pcall(function()
            getgenv().ReelPanel = nil
            getgenv().LockedFishingESP = nil
        end)
    end
end

UI.unloadConfirmArmed = false
table.insert(connections, UI.unloadButton.Activated:Connect(function()
    if not running then return end
    if uiSettings.confirmBeforeUnload then
        if not UI.unloadConfirmArmed then
            UI.unloadConfirmArmed = true
            UI.unloadButton.Text = "CONFIRM UNLOAD"
            task.delay(3, function()
                UI.unloadConfirmArmed = false
                if UI.unloadButton and UI.unloadButton.Parent then
                    UI.unloadButton.Text = "UNLOAD"
                end
            end)
            return
        end
        UI.unloadConfirmArmed = false
    end
    UI.unload()
end))

if getgenv then
    local handle = { Unload = UI.unload, Version = VERSION, Settings = uiSettings }
    getgenv().ReelPanel = handle
    getgenv().LockedFishingESP = handle -- backward-compatible unload alias
end

if loadedLegacyData then
    task.defer(function()
        if running then
            local migrated, migrationError = savePersistentDataNow()
            if not migrated then
                warn("[Reel Panel] Legacy settings loaded but migration save failed: " .. tostring(migrationError))
            end
        end
    end)
end

print(string.format("[Reel Panel] v%s loaded. %d fish species and %d bait types available. Tracers: %s (%d FPS, %d target cap, %d%% smoothness). Profile: %s. Auto Reel and Fish Logs remain removed. Diagnostics available in the Diagnostics tab.", VERSION, #SPECIES_NAMES, #BAIT_NAMES, tostring(tracerEnabled), TRACER_FPS, uiSettings.tracerMaxTargets, math.floor(TRACER_SMOOTHNESS * 100 + 0.5), PERFORMANCE_PROFILE))
