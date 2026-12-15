import Target
import Assembly

open GenericIndex

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨8 / Real.log 2, div_pos (by norm_num) (Real.log_pos (by norm_num)), 2, le_rfl, ?_⟩
  intro D hD d hd hdim
  let b := Nat.clog 2 D
  obtain ⟨k, hk, hkp, A, B, ha, hab, hspan⟩ :=
    power_bound b D (by omega) (Nat.le_pow_clog (by decide) D)
  obtain ⟨G, hG, hGspan⟩ := extend_pair hd hdim A B (hab hD) hspan
  refine ⟨k, hkp hD, ?_, G, hG, ?_⟩
  · exact (show (k : ℝ) ≤ 4 * b by exact_mod_cast hk).trans (ceiling_log_bound hD)
  · rw [wordSpan_range] at hGspan
    simpa only [WordEval, List.map_ofFn, Function.comp_def] using hGspan
