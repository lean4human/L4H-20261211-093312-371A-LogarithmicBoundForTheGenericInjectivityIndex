import Growth

open Matrix Set

namespace GenericIndex

theorem wordEval_map {R S α : Type*} [Ring R] [Ring S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R ≃ₐ[ℂ] S) (A : α → R) (w : List α) :
    f (WordEval A w) = WordEval (fun a => f (A a)) w := by
  induction w with
  | nil => exact map_one f
  | cons a w ih =>
    change f (A a * WordEval A w) = f (A a) * WordEval (fun a => f (A a)) w
    rw [map_mul, ih]

theorem wordSpan_map {R S α : Type*} [Ring R] [Ring S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R ≃ₐ[ℂ] S) (A : α → R) (k : ℕ) (h : WordSpan A k = ⊤) :
    WordSpan (fun a => f (A a)) k = ⊤ := by
  rw [wordSpan_range] at h ⊢
  have hm : (Submodule.span ℂ (Set.range (fun w : Fin k → α => WordEval A (List.ofFn w)))).map
      f.toLinearEquiv.toLinearMap = ⊤ := by
    rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr f.surjective]
  rw [Submodule.map_span, ← Set.range_comp] at hm
  have he : (⇑f.toLinearEquiv.toLinearMap ∘ (fun w : Fin k → α => WordEval A (List.ofFn w))) =
      (fun w : Fin k → α => WordEval (fun a => f (A a)) (List.ofFn w)) := by
    funext w
    exact wordEval_map f A (List.ofFn w)
  rwa [he] at hm

theorem enlarge_wordSpan {R α β : Type*} [Ring R] [Algebra ℂ R] (A : α → R) (B : β → R)
    (e : α → β) (he : ∀ a, B (e a) = A a) {k : ℕ} (h : WordSpan A k = ⊤) :
    WordSpan B k = ⊤ := by
  apply top_unique
  rw [← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl, rfl⟩
  apply Submodule.subset_span
  refine ⟨w.map e, by simp, ?_⟩
  simp only [WordEval, List.map_map, Function.comp_def, he]

def inclusion {m r : Type*} [DecidableEq m] (e : r ↪ m) : Matrix m r ℂ :=
  fun i j => if i = e j then 1 else 0

private theorem transpose_inclusion_mul {m r : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq r] (e : r ↪ m) : (inclusion e).transpose * inclusion e = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp [inclusion, Matrix.one_apply, e.injective.eq_iff, eq_comm]

private theorem reindex_pair {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    [DecidableEq m] [DecidableEq r] [DecidableEq n]
    (e : m ⊕ r ≃ n) (A B : Matrix (m ⊕ r) (m ⊕ r) ℂ)
    (ha : IsUnit A.det) (hAB : LinearIndependent ℂ ![A, B]) (k : ℕ)
    (h : WordSpan (pair A B) k = ⊤) :
    ∃ A' B' : Matrix n n ℂ, IsUnit A'.det ∧ LinearIndependent ℂ ![A', B'] ∧
      WordSpan (pair A' B') k = ⊤ := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  refine ⟨f A, f B, ?_, ?_, ?_⟩
  · simpa only [f, Matrix.det_reindexAlgEquiv] using ha
  · have he : (fun i : Fin 2 => f (![A, B] i)) = ![f A, f B] := by
      funext i
      fin_cases i <;> rfl
    rw [← he]
    exact hAB.map' f.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective)
  · have he : (fun b => f (pair A B b)) = pair (f A) (f B) := by
      funext b
      cases b <;> rfl
    rw [← he]
    exact wordSpan_map f (pair A B) k h

theorem power_bound (b : ℕ) (D : ℕ) (hD : 1 ≤ D) (hb : D ≤ 2 ^ b) :
    ∃ k : ℕ, k ≤ 4 * b ∧ (1 < D → 0 < k) ∧
      ∃ A B : Matrix (Fin D) (Fin D) ℂ,
        IsUnit A.det ∧ (1 < D → LinearIndependent ℂ ![A,B]) ∧ WordSpan (pair A B) k = ⊤ := by
  induction b generalizing D with
  | zero =>
    have hd : D = 1 := by simpa using Nat.le_antisymm hb hD
    subst D
    refine ⟨0, by omega, by omega, 1, 0, by simp, by omega, ?_⟩
    apply top_unique
    intro M _
    have he : M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      have h₁ : i = 0 := Subsingleton.elim _ _
      have h₂ : j = 0 := Subsingleton.elim _ _
      subst i j
      simp
    rw [he]
    apply Submodule.smul_mem
    exact word_mem (pair 1 0) []
  | succ b ih =>
    by_cases hd : D ≤ 2 ^ b
    · obtain ⟨k, hk, hk', A, B, ha, hab, hspan⟩ := ih D hD hd
      exact ⟨k, by omega, hk', A, B, ha, hab, hspan⟩
    · have hD' : 1 < D := by have := Nat.one_le_pow b 2 (by decide); omega
      let m := (D + 1) / 2
      let r := D / 2
      have hm : 0 < m := by dsimp [m]; omega
      have hr : 0 < r := by dsimp [r]; omega
      have hrm : r ≤ m := by dsimp [r,m]; omega
      have hsum : m + r = D := by dsimp [m,r]; omega
      have hmB : m ≤ 2 ^ b := by
        rw [pow_succ] at hb
        dsimp [m]
        omega
      let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
      let _ : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
      obtain ⟨k, hk, hk', A, B, ha, hab, hspan⟩ := ih m hm hmB
      let U := inclusion (Fin.castLEEmb hrm)
      obtain ⟨A', B', ha', hab', hspan'⟩ :=
        block_growth A B U U.transpose ha (transpose_inclusion_mul _) k hspan
      let e : Fin m ⊕ Fin r ≃ Fin D := finSumFinEquiv.trans (finCongr hsum)
      obtain ⟨A'', B'', ha'', hab'', hspan''⟩ := reindex_pair e A' B' ha' hab' (k+4) hspan'
      exact ⟨k+4, by omega, by omega, A'', B'', ha'', fun _ => hab'', hspan''⟩

end GenericIndex
