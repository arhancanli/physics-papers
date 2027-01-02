import Handover.Best
import Handover.Store
import Handover.Example

/-! Each statement of `Statement.lean` next to its proof, and the axioms used. -/

namespace Handover
universe u v

theorem check_one_cut : OneCut.{u, v} := one_cut
theorem check_one_cut_store : OneCutStore.{u, v} := one_cut_store
theorem check_map_lemma : MapLemma.{u, v} := map_lemma
theorem check_device : Device := device
theorem check_best_constant : BestConstant := best_constant
theorem check_one_quantum : OneQuantum := one_quantum
theorem check_control : Control := control
theorem check_lorentz_algebra : LorentzAlgebra := lorentz_algebra
theorem check_growth : Growth := growth
theorem check_lorentz_beam : LorentzBeam := lorentz_beam
theorem check_large_stores : LargeStores := large_stores

end Handover

#print axioms Handover.check_one_cut
#print axioms Handover.check_one_cut_store
#print axioms Handover.check_map_lemma
#print axioms Handover.check_device
#print axioms Handover.check_best_constant
#print axioms Handover.check_one_quantum
#print axioms Handover.check_control
#print axioms Handover.check_lorentz_algebra
#print axioms Handover.check_growth
#print axioms Handover.check_lorentz_beam
#print axioms Handover.check_large_stores
#print axioms Handover.beam_example
#print axioms Handover.store_example
#print axioms Handover.map_example
