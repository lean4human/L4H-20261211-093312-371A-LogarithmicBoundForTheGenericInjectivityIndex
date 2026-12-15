import Mathlib

open Filter Set
open scoped Topology BigOperators Matrix.Norms.Elementwise

namespace GenericIndex

def WordEval {R α : Type*} [Monoid R] (A : α → R) (w : List α) : R :=
  (w.map A).prod

def WordSpan {R α : Type*} [Ring R] [Algebra ℂ R] (A : α → R) (k : ℕ) : Submodule ℂ R :=
  Submodule.span ℂ {v | ∃ w : List α, w.length = k ∧ WordEval A w = v}

theorem word_mem {R α : Type*} [Ring R] [Algebra ℂ R] (A : α → R) (w : List α) :
    WordEval A w ∈ WordSpan A w.length :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

theorem wordSpan_range {R α : Type*} [Ring R] [Algebra ℂ R] (A : α → R) (k : ℕ) :
    WordSpan A k = Submodule.span ℂ (Set.range (fun w : Fin k → α => WordEval A (List.ofFn w))) := by
  unfold WordSpan
  apply congrArg (Submodule.span ℂ)
  ext v
  constructor
  · rintro ⟨w, rfl, rfl⟩
    refine ⟨fun i => w[i], ?_⟩
    change WordEval A (List.ofFn fun i => w[i.val]) = WordEval A w
    rw [List.ofFn_getElem]
  · rintro ⟨w, rfl⟩
    exact ⟨List.ofFn w, List.length_ofFn, rfl⟩

theorem wordSpan_sandwich {R α : Type*} [Ring R] [Algebra ℂ R]
    (A : α → R) {k : ℕ} {v : R} (hv : v ∈ WordSpan A k) (l r : α) :
    A l * v * A r ∈ WordSpan A (k + 2) := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨s, rfl, rfl⟩ := hw
    have hlen : ((l :: s) ++ [r]).length = s.length + 2 := by simp [Nat.add_assoc]
    rw [← hlen]
    simpa [WordEval, List.prod_append, mul_assoc] using word_mem A ((l :: s) ++ [r])
  | zero => simp
  | add a b ha hb ih₁ ih₂ =>
    simpa only [mul_add, add_mul] using (WordSpan A (k + 2)).add_mem ih₁ ih₂
  | smul t x hx ih =>
    simpa only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] using
      (WordSpan A (k + 2)).smul_mem t ih

theorem span_eq_top_eventually {E α ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype ι] [TopologicalSpace α]
    (vectors : α → ι → E) (x : α) (h : Submodule.span ℂ (Set.range (vectors x)) = ⊤)
    (hc : Continuous vectors) :
    ∀ᶠ y in 𝓝 x, Submodule.span ℂ (Set.range (vectors y)) = ⊤ := by
  classical
  let b := Module.finBasis ℂ E
  have hex (i : Fin (Module.finrank ℂ E)) :
      ∃ c : ι →₀ ℂ, Finsupp.linearCombination ℂ (vectors x) c = b i := by
    apply Finsupp.mem_span_range_iff_exists_finsupp.mp
    rw [h]
    exact Submodule.mem_top
  choose coeff hcoeff using hex
  let perturbed := fun y (i : Fin (Module.finrank ℂ E)) =>
    Finsupp.linearCombination ℂ (vectors y) (coeff i)
  have hpert : Continuous perturbed := by
    apply continuous_pi
    intro i
    change Continuous (fun y => Finsupp.linearCombination ℂ (vectors y) (coeff i))
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    exact continuous_finsetSum _ fun j _ => continuous_const.smul ((continuous_apply j).comp hc)
  have hb : perturbed x = b := funext hcoeff
  have hli : LinearIndependent ℂ (perturbed x) := hb ▸ b.linearIndependent
  have hnb := hli.eventually
  filter_upwards [hpert.continuousAt.eventually hnb] with y hy
  have htop : Submodule.span ℂ (Set.range (perturbed y)) = ⊤ :=
    hy.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)
  apply top_unique
  rw [← htop]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨coeff i, rfl⟩

theorem wordEval_continuous {R α ι : Type*} [Monoid R] [TopologicalSpace R]
    [ContinuousMul R] [TopologicalSpace α] (A : α → ι → R)
    (hA : ∀ i, Continuous (fun a => A a i)) (w : List ι) :
    Continuous (fun a => WordEval (A a) w) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih => exact (hA i).mul ih

theorem wordSpan_eq_top_eventually {m α ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] [TopologicalSpace α]
    (A : α → ι → Matrix m m ℂ) (hA : ∀ i, Continuous (fun a => A a i))
    (x : α) (k : ℕ) (h : WordSpan (A x) k = ⊤) :
    ∀ᶠ y in 𝓝 x, WordSpan (A y) k = ⊤ := by
  simp only [wordSpan_range] at h ⊢
  exact span_eq_top_eventually (E := Matrix m m ℂ) (fun t (w : Fin k → ι) =>
    WordEval (A t) (List.ofFn w)) x h
    (continuous_pi fun w => wordEval_continuous A hA (List.ofFn w))

end GenericIndex
