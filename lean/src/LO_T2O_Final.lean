import LO_T2O_Statement
import LO_T2O_GEO_Main
import LO_T2O_LO_Occupancy
import LO_T2O_LO_GlobalTest
import LO_T2O_LO_PerCharge
import LO_T2O_LO_Gain

/-!
# Final Unconditional Observation-Centred Theorem 2 Lieb–Oxford Bound

Assembles the observation-centred proof of Theorem 2 unconditionally on Lean v4.36.0:
- Cluster GEO (`LO_T2O_GEO_Main`): `GEO.packing` (`T2OPackingStatement`),
  `GEO.weight` (`T2OWeightStatement`), `GEO.variation` (`T2OVariationStatement`);
- Cluster LO (`LO_T2O_LO_*`): `LO.occupancy` (`T2OOccupancyStatement`),
  `LO.globalTest` (`T2OGlobalTestStatement`), `LO.perCharge_of` (`T2OPerChargeStatement`),
  `LO.gain_of` (`T2OGainStatement`);
- Reduction (`LO_T2O_Statement`): `liebOxford_T2O_of`,

yielding the unconditional bound
`C_LO ≤ 9 / (10 * (3 / (4 * π)) ^ (1 / 3)) - 4835975862049408 / 10 ^ 38`.
-/

namespace LiebOxford.Blueprint.T2O

/-- Unconditional per-charge inequality (`T2OPerChargeStatement`, Lemma S14 of the Supplemental Material), combining
cluster GEO (`packing`, `weight`, `variation`) with cluster LO (`occupancy`). -/
theorem perCharge : T2OPerChargeStatement :=
  LO.perCharge_of GEO.packing GEO.weight GEO.variation LO.occupancy

/-- Unconditional uniform gain (`T2OGainStatement`, Proposition S15 of the Supplemental Material), combining
`perCharge` (Lemma S14) and `LO.globalTest` (Lemma S9). -/
theorem gain : T2OGainStatement :=
  LO.gain_of perCharge LO.globalTest

end LiebOxford.Blueprint.T2O

namespace LiebOxford

/-- **Unconditional Observation-Centred Theorem 2:**
`C_LO ≤ 9 / (10 * (3 / (4 * π)) ^ (1 / 3)) - 4835975862049408 / 10 ^ 38`
for every `N`-body state. -/
theorem liebOxford_T2O :
    LiebOxford.LiebOxfordUpperBound
      (9 / (10 * ((3 / (4 * Real.pi)) ^ (1 / 3 : ℝ))) - 4835975862049408 / 10 ^ 38) :=
  Blueprint.T2O.liebOxford_T2O_of Blueprint.T2O.gain

end LiebOxford

#print axioms LiebOxford.Blueprint.T2O.GEO.packing
#print axioms LiebOxford.Blueprint.T2O.GEO.weight
#print axioms LiebOxford.Blueprint.T2O.GEO.variation
#print axioms LiebOxford.Blueprint.T2O.LO.occupancy
#print axioms LiebOxford.Blueprint.T2O.LO.globalTest
#print axioms LiebOxford.Blueprint.T2O.LO.perCharge_of
#print axioms LiebOxford.Blueprint.T2O.LO.gain_of
#print axioms LiebOxford.Blueprint.T2O.perCharge
#print axioms LiebOxford.Blueprint.T2O.gain
#print axioms LiebOxford.liebOxford_T2O
