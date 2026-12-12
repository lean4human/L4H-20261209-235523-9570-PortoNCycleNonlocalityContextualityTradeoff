-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.QuantumContext.NCycleNonlocalityContextualityTradeoff

section

open D5.S3.Estimation.DecisionRisk.DescentDefectBounds (deterministicPostprocess)
open D5.S3.QuantumContext.NCycleNonlocalityContextualityTradeoff
  (IsND IsNSND bobMarginal productBehavior deterministic IsGeneralizedLocal
    IsNoncontextual IsNormalizedGBell IsNormalizedNC claim)

private theorem nsnd_iff_target {n : ℕ} (p : NCycleBellBehavior n) :
    IsNSND p ↔ NCycleIsNSND p := by
  simp only [IsNSND, NCycleIsNSND]

private theorem target_generalizedLocal {n : ℕ} {p : NCycleBellBehavior n}
    (hp : IsGeneralizedLocal p) : NCycleIsGeneralizedLocal p := by
  unfold IsGeneralizedLocal at hp
  unfold NCycleIsGeneralizedLocal
  refine convexHull_mono ?_ hp
  rintro q ⟨α, r, hα, hr, hq⟩
  refine ⟨α, r, ⟨hα.1, hα.2⟩, ?_, ?_⟩
  · simpa only [IsND, NCycleIsND] using hr
  · simpa only [productBehavior, NCycleProduct] using hq

private theorem deterministic_eq_target {n : ℕ} (s : Fin n → Bool) :
    deterministic s = NCycleDeterministic s := by
  funext i b c
  simp only [deterministic, deterministicPostprocess, NCycleDeterministic, Prod.mk.injEq] <;>
    split_ifs <;> rfl

private theorem target_noncontextual {n : ℕ} {r : NCycleBobBehavior n}
    (hr : IsNoncontextual r) : NCycleIsNoncontextual r := by
  unfold IsNoncontextual at hr
  unfold NCycleIsNoncontextual
  refine convexHull_mono ?_ hr
  rintro q ⟨s, hq⟩
  exact ⟨s, (deterministic_eq_target s).symm.trans hq⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn f t hf ht p hp
  have hf' : IsNormalizedGBell f := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      exact hf.1 q (target_generalizedLocal hq)
    · intro q hq
      exact hf.2.1 q ((nsnd_iff_target q).mp hq)
    · obtain ⟨q, hq, hmax⟩ := hf.2.2
      exact ⟨q, (nsnd_iff_target q).mpr hq, hmax⟩
  have ht' : IsNormalizedNC t := by
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      exact ht.1 r (target_noncontextual hr)
    · intro q hq
      simpa only [bobMarginal, NCycleBobMarginal] using ht.2.1 q ((nsnd_iff_target q).mp hq)
    · obtain ⟨q, hq, hmax⟩ := ht.2.2
      refine ⟨q, (nsnd_iff_target q).mpr hq, ?_⟩
      simpa only [bobMarginal, NCycleBobMarginal] using hmax
  have tradeoff := D5.S3.QuantumContext.NCycleNonlocalityContextualityTradeoff.result
  unfold claim at tradeoff
  simpa only [bobMarginal, NCycleBobMarginal] using
    tradeoff n hn f t hf' ht' p ((nsnd_iff_target p).mpr hp)

end
