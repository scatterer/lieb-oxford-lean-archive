import LO_T2O_GEO_Packing
import LO_T2O_GEO_Weight
import LO_T2O_GEO_Variation

/-! Abstract geometry of the observation-centred proof of Theorem 2. -/

namespace LiebOxford.Blueprint.T2O.GEO

theorem packing : T2OPackingStatement := packing_proof

theorem weight : T2OWeightStatement := weight_proof

theorem variation : T2OVariationStatement := variation_proof

end LiebOxford.Blueprint.T2O.GEO

#print axioms LiebOxford.Blueprint.T2O.GEO.packing
#print axioms LiebOxford.Blueprint.T2O.GEO.weight
#print axioms LiebOxford.Blueprint.T2O.GEO.variation
