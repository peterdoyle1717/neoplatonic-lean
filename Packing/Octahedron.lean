import Packing.Octahedron.Combinatorics
import Packing.Octahedron.GaleParity
import Packing.Octahedron.HyperbolicRadius
import Packing.Octahedron.NormalizedGram
import Packing.Octahedron.CompletionAlgebra
import Packing.Octahedron.FourPointWall
import Packing.Octahedron.WallAlgebra
import Packing.Octahedron.SelectedRootAlgebra
import Packing.Octahedron.SaturatedChart
import Packing.Octahedron.BoundaryInertia
import Packing.Octahedron.QuarticRootCount
import Packing.Octahedron.AuxiliaryGram
import Packing.Octahedron.OpenTopAlgebra
import Packing.Octahedron.GaleTangent
import Packing.Octahedron.TwoTieKernel
import Packing.Octahedron.GaleOrder
import Packing.Octahedron.GaleOrderWeak
import Packing.Octahedron.TiedSelection
import Packing.Octahedron.KernelPatterns
import Packing.Octahedron.CollisionAssembly
import Packing.Octahedron.DefectThreshold
import Packing.Octahedron.SchurDerivative
import Packing.Octahedron.GaleMidpoint
import Packing.Octahedron.InertiaCount
import Packing.Octahedron.GaleRowVanishing
import Packing.Octahedron.LinkBridge
import Packing.Octahedron.CompletionGraph
import Packing.Octahedron.RootCount
import Packing.Octahedron.ChartLocalHomeo
import Packing.Octahedron.CoveringAnchor
import Packing.Octahedron.PropernessPieces
import Packing.Octahedron.RegularOpen
import Packing.Octahedron.FinalAssembly
import Packing.Octahedron.LorentzPersistence
import Packing.Octahedron.PhysicalOpen
import Packing.Octahedron.LinkOpen
import Packing.Octahedron.CornerLinks
import Packing.Octahedron.Anchor
import Packing.Octahedron.AnchorCorners
import Packing.Octahedron.LorentzTriangle
import Packing.Octahedron.CornerBridge
import Packing.Octahedron.GaleDuality
import Packing.Octahedron.GaleParam
import Packing.Octahedron.GaleExist
import Packing.Octahedron.GaleRegion
import Packing.Octahedron.Fixtures

/-!
# The finite octahedral CP packet

Umbrella import for `Packing/Octahedron/*`.  Not yet added to the `Packing`
root; that happens only after the complete packet builds.

Modules in dependency order:
`Combinatorics`, `GaleParity`, `HyperbolicRadius`, `NormalizedGram`, `FourPointWall`,
`CompletionAlgebra`, `WallAlgebra`, `SelectedRootAlgebra`, `SaturatedChart`, `BoundaryInertia`, `QuarticRootCount`, `AuxiliaryGram`, `OpenTopAlgebra`, `GaleTangent`, `TwoTieKernel`, `GaleOrder`, `GaleOrderWeak`, `TiedSelection`, `KernelPatterns`, `CollisionAssembly`, `DefectThreshold`, `SchurDerivative`, `GaleMidpoint`, `InertiaCount`, `GaleRowVanishing`, `LinkBridge`, `CompletionGraph`, `RootCount`, `ChartLocalHomeo`, `CoveringAnchor`, `PropernessPieces`, `RegularOpen`, `FinalAssembly`, `LorentzPersistence`, `PhysicalOpen`, `LinkOpen`, `CornerLinks`, `Anchor`, `AnchorCorners`, `LorentzTriangle`, `CornerBridge`, `GaleDuality`, `GaleParam`, `GaleExist`, `GaleRegion`, `Fixtures`.  The dependency audit is the separately built
`Packing.Octahedron.AxiomCheck`.
-/
