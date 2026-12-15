import Dimensions

open Matrix Set

namespace GenericIndex

private theorem sum_extend_inl {V : Type*} [AddCommGroup V] [Module ℂ V]
    {g : Fin 2 → V} (hg : LinearIndependent ℂ g) (i : Fin 2) :
    Module.Basis.sumExtend hg (Sum.inl i) = g i := by
  simp only [Module.Basis.sumExtend, Module.Basis.reindex_apply,
    Module.Basis.coe_extend]
  rfl

theorem extend_pair {D d k : ℕ} (hd : 2 ≤ d) (hD : d ≤ D ^ 2)
    (A B : Matrix (Fin D) (Fin D) ℂ)
    (hli : LinearIndependent ℂ ![A,B]) (hspan : WordSpan (pair A B) k = ⊤) :
    ∃ G : Fin d → Matrix (Fin D) (Fin D) ℂ, LinearIndependent ℂ G ∧ WordSpan G k = ⊤ := by
  classical
  let β := Module.Basis.sumExtendIndex hli
  let basis := Module.Basis.sumExtend hli
  let _ : Finite (Fin 2 ⊕ β) := Module.Finite.finite_basis basis
  let _ : Finite β := Finite.of_injective (Sum.inr : β → Fin 2 ⊕ β) Sum.inr_injective
  let _ : Fintype β := Fintype.ofFinite β
  have hcard : 2 + Fintype.card β = D ^ 2 := by
    have h := (Module.finrank_eq_card_basis basis).symm
    rwa [Fintype.card_sum, Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one, ← pow_two] at h
  let emb : Fin (d - 2) ↪ β :=
    (Fin.castLEEmb (by omega : d - 2 ≤ Fintype.card β)).trans (Fintype.equivFin β).symm.toEmbedding
  let idx : Fin d ≃ Fin 2 ⊕ Fin (d - 2) :=
    (finCongr (by omega : d = 2 + (d - 2))).trans finSumFinEquiv.symm
  let inj : Fin d → Fin 2 ⊕ β := fun i => Sum.map id emb (idx i)
  have hinj : Function.Injective inj :=
    (Sum.map_injective.mpr ⟨Function.injective_id, emb.injective⟩).comp idx.injective
  let G := fun i => basis (inj i)
  have hliG : LinearIndependent ℂ G := basis.linearIndependent.comp inj hinj
  let bo : Bool → Fin 2 := fun b => if b then 1 else 0
  have hre (b : Bool) : G (idx.symm (Sum.inl (bo b))) = pair A B b := by
    change basis (Sum.map id emb (idx (idx.symm (Sum.inl (bo b))))) = _
    rw [Equiv.apply_symm_apply]
    change basis (Sum.inl (bo b)) = _
    rw [sum_extend_inl hli]
    cases b <;> rfl
  exact ⟨G,hliG,enlarge_wordSpan _ _ _ hre hspan⟩

theorem ceiling_log_bound {D : ℕ} (hD : 2 ≤ D) :
    (4 * Nat.clog 2 D : ℝ) ≤ (8 / Real.log 2) * Real.log (D : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hclog : 0 < Nat.clog 2 D := Nat.clog_pos (by decide) hD
  have hlt : ((2 : ℝ) ^ (Nat.clog 2 D - 1)) < (D : ℝ) := by
    exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < (2 : ℕ)) hD
  have hL := Real.log_lt_log (by positivity : 0 < (2 : ℝ) ^ (Nat.clog 2 D - 1)) hlt
  rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 D), Nat.cast_one] at hL
  have hL2 : Real.log 2 ≤ Real.log (D : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hD)
  have he : (4 * (Nat.clog 2 D : ℝ)) * Real.log 2 ≤ 8 * Real.log (D : ℝ) := by
    nlinarith
  calc
    _ = (4 * (Nat.clog 2 D : ℝ)) := rfl
    _ ≤ (8 * Real.log (D : ℝ)) / Real.log 2 := (le_div_iff₀ hlog2).mpr he
    _ = _ := by ring

end GenericIndex
