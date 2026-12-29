module

public import InvariantTensorRank.Generators
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Tensor
open scoped Classical
universe u

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem flag_selection (S : ℕ → Finset V) (hm : Monotone S) (n : ℕ) :
    ∃ b ⊆ (S n : Set V), LinearIndepOn ℚ id b ∧
      ∀ j ≤ n, (S j : Set V) ⊆ Submodule.span ℚ (b ∩ (S j : Set V)) := by
  induction n with
  | zero =>
    obtain ⟨b,hb,_,hs,hi⟩ := exists_linearIndepOn_id_extension
      (K := ℚ) (s := ∅) (linearIndependent_empty ℚ V) (Set.empty_subset (S 0 : Set V))
    refine ⟨b,hb,hi,fun j hj => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj,Set.inter_eq_self_of_subset_left hb]
    exact hs
  | succ n ih =>
    obtain ⟨b,hb,hi,hs⟩ := ih
    obtain ⟨a,ha,hba,ht,hli⟩ := exists_linearIndepOn_id_extension hi
      (show b ⊆ (S (n+1) : Set V) from fun _ hy => hm (Nat.le_succ n) (hb hy))
    refine ⟨a,ha,hli,fun j hj => ?_⟩
    rcases hj.eq_or_lt with rfl|hj
    · rwa [Set.inter_eq_self_of_subset_left ha]
    exact fun _ hy => Submodule.span_mono (Set.inter_subset_inter_left _ hba)
      (hs j (Nat.le_of_lt_succ hj) hy)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {I : ι → Type*} [∀ i, Fintype (I i)]

abbrev OrderedBasis (I : ι → Type*) [∀ i, Fintype (I i)] :=
  Module.Basis (Fin (Fintype.card (∀ i, I i))) ℚ ((∀ i, I i) → ℚ)

def initial (B : OrderedBasis I) (n : ℕ) : Finset ((∀ i, I i) → ℚ) :=
  (Finset.univ.filter fun j => j.val < n).image B

theorem span_extend {A : Type*} (S T : Finset A) (K : Type*) [Field K] [CharZero K]
    {M : Type*} (f : A → M → ℚ)
    (hs : ∀ y ∈ S, f y ∈ Submodule.span ℚ (f '' (T : Set A))) :
    Submodule.span K ((fun y => algebraMap ℚ K ∘ f y) '' (S : Set A)) ≤
    Submodule.span K ((fun y => algebraMap ℚ K ∘ f y) '' (T : Set A)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  have h (x : M → ℚ) (hx : x ∈ Submodule.span ℚ (f '' (T : Set A))) :
      algebraMap ℚ K ∘ x ∈ Submodule.span K ((fun y => algebraMap ℚ K ∘ f y) '' (T : Set A)) := by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w,hw,rfl⟩ := hz
      exact Submodule.subset_span ⟨w,hw,rfl⟩
    | zero =>
      rw [show algebraMap ℚ K ∘ (0 : M → ℚ) = 0 by ext; simp]
      exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
      rw [show algebraMap ℚ K ∘ (a+b) = algebraMap ℚ K ∘ a + algebraMap ℚ K ∘ b by ext; simp]
      exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rw [show algebraMap ℚ K ∘ (c • a) = algebraMap ℚ K c • (algebraMap ℚ K ∘ a) by ext; simp]
      exact Submodule.smul_mem _ _ ha
  exact h _ (hs y hy)

/-- Complete a chain of rank-one spans to a basis preserving every initial span. -/
theorem ordered_basis (S : ℕ → Finset ((∀ i, I i) → ℚ)) (hm : Monotone S)
    (hp : ∀ j, ∀ y ∈ S j, rank y = 1) (n : ℕ) :
    ∃ B : OrderedBasis I, (∀ j, rank (B j) = 1) ∧
      ∀ j ≤ n, ∀ (K : Type u) [Field K] [CharZero K],
        rationalSpan K (S j) ≤ rationalSpan K (initial B (S j).card) := by
  let A := (∀ i, I i) → ℚ
  obtain ⟨b,hb,hi,hs⟩ := flag_selection S hm n
  let e₀ := Pi.basisFun ℚ (∀ i, I i)
  have he₀ (x : ∀ i, I i) : rank (e₀ x) = 1 := by
    have hne : e₀ x ≠ 0 := e₀.ne_zero x
    refine le_antisymm (Tensor.rank_le ?_)
      (Nat.one_le_iff_ne_zero.mpr (mt (rank_zero_iff _).mp hne))
    refine ⟨fun _ => 1,fun _ i y => if y = x i then 1 else 0,fun y => ?_⟩
    simp [e₀,Pi.basisFun_apply,Pi.single_apply,Finset.prod_boole,← funext_iff]
  obtain ⟨a,ha,hba,ht,hli⟩ := exists_linearIndepOn_id_extension hi
    (show b ⊆ b ∪ Set.range e₀ from Set.subset_union_left)
  have hpure (x : a) : rank x.val = 1 := by
    rcases ha x.property with hy|⟨y,hy⟩
    · exact hp n _ (hb hy)
    · rw [← hy]; exact he₀ y
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : a → A)) := by
    rw [Subtype.range_coe,← e₀.span_eq]
    exact Submodule.span_le.mpr (fun _ hx => ht (Or.inr hx))
  let E := Module.Basis.mk (show LinearIndependent ℚ ((↑) : a → A) from hli) htop
  let _ : Fintype a := (LinearIndependent.set_finite_of_isNoetherian hli).fintype
  have he : Fintype.card a = Fintype.card (∀ i, I i) :=
    (Module.finrank_eq_card_basis E).symm.trans (Module.finrank_pi ℚ)
  let e := (Fintype.equivFinOfCardEq he).symm
  have h (x : A) : ∃ j, x ∈ S j ∨ n < j := ⟨n+1,Or.inr (by omega)⟩
  let w := fun i => Nat.find (h (e i).val)
  let f := (Tuple.sort w).trans e
  let B := E.reindex f.symm
  have hB (i) : B i = (f i).val := by simp [B,E]
  have hmem (i j) (hj : j ≤ n) : (w ∘ Tuple.sort w) i ≤ j ↔ B i ∈ S j := by
    rw [hB]
    change Nat.find (h (f i).val) ≤ j ↔ _
    constructor
    · intro hle
      exact hm hle ((Nat.find_spec (h (f i).val)).resolve_right (not_lt.mpr (hle.trans hj)))
    exact fun hy => Nat.find_min' _ (Or.inl hy)
  refine ⟨B,fun i => hB i ▸ hpure (f i),fun j hj K _ _ => ?_⟩
  apply span_extend (S j) (initial B (S j).card) K id
  intro y hy
  rw [Set.image_id]
  refine Submodule.span_mono ?_ (hs j hj hy)
  rintro x ⟨hx,hx'⟩
  obtain ⟨i,hi⟩ := f.surjective ⟨x,hba hx⟩
  have hxB : B i = x := (hB i).trans (congrArg Subtype.val hi)
  refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hxB⟩
  have hlt := (Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort w)).mpr
    ((hmem i j hj).mpr (hxB.symm ▸ hx'))
  exact hlt.trans_le (Finset.card_le_card_of_injOn B
    (fun k hk => (hmem k j hj).mp (Finset.mem_filter.mp hk).2) B.injective.injOn)

end InvariantTensorRank
