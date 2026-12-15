import Blocks

open Matrix Filter Set
open scoped Topology BigOperators Matrix.Norms.Elementwise

namespace GenericIndex

theorem eventually_exists_nonzero {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0 : ℝ), P x) :
    ∃ x : ℝ, x ≠ 0 ∧ P x := by
  obtain ⟨ε, he, hp⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε / 2, by linarith, hp ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
  linarith

def topProjection {m r : Type*} : Matrix (m ⊕ r) (m ⊕ r) ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun := Matrix.toBlocks₁₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem topProjection_continuous {m r : Type*} :
    Continuous (topProjection (m := m) (r := r)) := by
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (Sum.inl j)).comp (continuous_apply (Sum.inl i))

private theorem top_lift_mul {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    (X : Matrix m m ℂ) (Y : Matrix (m ⊕ r) (m ⊕ r) ℂ) :
    (liftTop X * Y).toBlocks₁₁ = X * Y.toBlocks₁₁ := by
  nth_rw 1 [← Y.fromBlocks_toBlocks]
  simp [liftTop, Matrix.fromBlocks_multiply]

theorem top_word_lift {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    (G : Bool → Matrix m m ℂ) (w : List Bool) :
    topProjection (r := r) (WordEval (fun g => liftTop (G g)) w) = WordEval G w := by
  change (WordEval (fun g => liftTop (G g)) w).toBlocks₁₁ = _
  induction w with
  | nil =>
    change (1 : Matrix (m ⊕ r) (m ⊕ r) ℂ).toBlocks₁₁ = 1
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  | cons b w ih =>
    change Matrix.toBlocks₁₁ (liftTop (r := r) (G b) * WordEval (fun g => liftTop (G g)) w) = G b * WordEval G w
    rw [top_lift_mul, ih]

theorem full_top_after_sandwich {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    (A : Matrix m m ℂ) (ha : IsUnit A.det)
    (G : Bool → Matrix (m ⊕ r) (m ⊕ r) ℂ) (hG : G false = liftTop A) (k : ℕ)
    (hspan : Submodule.span ℂ (Set.range (fun w : Fin k → Bool =>
      topProjection (WordEval G (List.ofFn w)))) = ⊤) (X : Matrix m m ℂ) :
    liftTop X ∈ WordSpan G (k + 2) := by
  have hmap : (WordSpan G k).map topProjection = ⊤ := by
    rw [wordSpan_range, Submodule.map_span, ← Set.range_comp]
    exact hspan
  have hmem : A⁻¹ * X * A⁻¹ ∈ (WordSpan G k).map topProjection := by
    rw [hmap]
    exact Submodule.mem_top
  obtain ⟨M, hM, he⟩ := Submodule.mem_map.mp hmem
  have hr := wordSpan_sandwich G hM false false
  change M.toBlocks₁₁ = A⁻¹ * X * A⁻¹ at he
  rw [hG, sandwich_top, he] at hr
  have hk : A * (A⁻¹ * X * A⁻¹) * A = X := by
    rw [← Matrix.mul_assoc A (A⁻¹ * X) A⁻¹, ← Matrix.mul_assoc A A⁻¹ X,
      Matrix.mul_nonsing_inv A ha, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul A ha, Matrix.mul_one]
  simpa only [hk] using hr

theorem block_growth {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    [Nonempty m] [Nonempty r]
    (A B : Matrix m m ℂ) (U : Matrix m r ℂ) (V : Matrix r m ℂ)
    (ha : IsUnit A.det) (hVU : V * U = 1) (k : ℕ)
    (hk : WordSpan (pair A B) k = ⊤) :
    ∃ A' B' : Matrix (m ⊕ r) (m ⊕ r) ℂ,
      IsUnit A'.det ∧ LinearIndependent ℂ ![A', B'] ∧ WordSpan (pair A' B') (k + 4) = ⊤ := by
  let G (t : ℝ) := pair (liftTop (r := r) A) (Matrix.fromBlocks B ((t : ℂ) • U) ((t : ℂ) • V) 0)
  have hGc (i : Bool) : Continuous (fun t => G t i) := by
    cases i with
    | false => exact continuous_const
    | true =>
      change Continuous (fun t : ℝ => Matrix.fromBlocks B ((t : ℂ) • U) ((t : ℂ) • V) 0)
      exact continuous_fromBlocks _ _ _ _ continuous_const (Complex.continuous_ofReal.smul continuous_const)
        (Complex.continuous_ofReal.smul continuous_const) continuous_const
  let eval t (w : Fin k → Bool) := topProjection (WordEval (G t) (List.ofFn w))
  have hz : G 0 = fun b => liftTop ((pair A B) b) := by
    funext b
    cases b <;> simp [G, pair, liftTop]
  have he : eval 0 = fun w => WordEval (pair A B) (List.ofFn w) := by
    funext w
    change topProjection (WordEval (G 0) (List.ofFn w)) = _
    rw [hz, top_word_lift]
  have h0 : Submodule.span ℂ (Set.range (eval 0)) = ⊤ := by
    rw [he, ← wordSpan_range]
    exact hk
  have hc : Continuous eval := continuous_pi fun w =>
    topProjection_continuous.comp (wordEval_continuous G hGc (List.ofFn w))
  obtain ⟨t, ht, hspan⟩ := eventually_exists_nonzero (span_eq_top_eventually eval 0 h0 hc)
  let tC : ℂ := t
  have htC : tC ≠ 0 := by dsimp [tC]; exact_mod_cast ht
  have hscaled : (tC⁻¹ • V) * (tC • U) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ htC, one_smul, hVU]
  have hscaled' : (tC • V) * (tC⁻¹ • U) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ htC, one_smul, hVU]
  have hgen : WordSpan (G t) (k + 4) = ⊤ :=
    block_generation A B (tC • U) (tC • V) (tC⁻¹ • V) (tC⁻¹ • U)
      ha hscaled hscaled' (k + 2) (full_top_after_sandwich A ha (G t) rfl k hspan)
  let Aδ (z : ℝ) := Matrix.fromBlocks A 0 0 ((z : ℂ) • (1 : Matrix r r ℂ))
  let H (z : ℝ) := pair (Aδ z) (G t true)
  have hHc (i : Bool) : Continuous (fun z => H z i) := by
    cases i with
    | false =>
      exact continuous_fromBlocks _ _ _ _ continuous_const continuous_const continuous_const
        (Complex.continuous_ofReal.smul continuous_const)
    | true => exact continuous_const
  have hH0 : H 0 = G t := by funext i; cases i <;> simp [H, G, pair, Aδ, liftTop]
  obtain ⟨z, hz', hzgen⟩ := eventually_exists_nonzero
    (wordSpan_eq_top_eventually H hHc 0 (k + 4) (hH0.symm ▸ hgen))
  refine ⟨Aδ z, G t true, ?_, ?_, hzgen⟩
  · have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz'
    change IsUnit (Matrix.fromBlocks A 0 0 ((z : ℂ) • (1 : Matrix r r ℂ))).det
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one]
    exact ha.mul ((isUnit_iff_ne_zero.mpr hzC).pow _)
  · rw [linearIndependent_fin2]
    change G t true ≠ 0 ∧ ∀ a : ℂ, a • G t true ≠ Aδ z
    have hU : tC • U ≠ 0 := by
      intro hzero
      rw [hzero, Matrix.mul_zero] at hscaled
      exact zero_ne_one hscaled
    constructor
    · intro hzero
      have he := congrArg Matrix.toBlocks₁₂ hzero
      apply hU
      ext i j
      exact congrArg (fun M : Matrix m r ℂ => M i j) he
    · intro a hEq
      have h12 := congrArg Matrix.toBlocks₁₂ hEq
      have hazero : a • (tC • U) = 0 := by
        ext i j
        exact congrArg (fun M : Matrix m r ℂ => M i j) h12
      have haz : a = 0 := (smul_eq_zero.mp hazero).resolve_right hU
      have h11 := congrArg Matrix.toBlocks₁₁ hEq
      have ha0 : A = 0 := by
        subst a
        rw [zero_smul] at h11
        ext i j
        exact congrArg (fun M : Matrix m m ℂ => M i j) h11.symm
      exact (isUnit_iff_ne_zero.mp ha) (by rw [ha0, Matrix.det_zero])

end GenericIndex
