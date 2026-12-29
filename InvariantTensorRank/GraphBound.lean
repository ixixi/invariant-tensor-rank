module

public import InvariantTensorRank.Binary

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Equiv
open scoped Classical

variable {K Q ι M B : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable [Fintype Q] [Fintype M] [Fintype B]

omit [DecidableEq ι] in
theorem broadcast_value (d : Q) (w : M → ι → Prop) (h : ∀ j, ∃ i, w j i)
    (x : ι → M → Q) :
    broadcast d w K x = if ∃ y, (fun i => view d w i y) = x then 1 else 0 := by
  unfold broadcast
  split_ifs with he
  · obtain ⟨y,rfl⟩ := he
    rw [Fintype.sum_eq_single y]
    · simp
    intro z hz
    apply ite_eq_right
    intro e
    apply hz
    funext j
    obtain ⟨i,hi⟩ := h j
    simpa only [view,hi,ite_true] using congrFun (congrFun e i) j
  exact Finset.sum_eq_zero fun y _ => ite_eq_right (fun e => he ⟨y,e⟩)

theorem broadcast_mono [DecidableEq B] [DecidableEq M] (K : Type*) [Field K] (d : Q) (w : M → ι → Prop) (h : ∀ j, ∃ i, w j i)
    (e : B ↪ M) : rank (broadcast d (w ∘ e) K) ≤ rank (broadcast d w K) ∧
      asymptoticRank (broadcast d (w ∘ e) K) ≤ asymptoticRank (broadcast d w K) := by
  let L := fun x : B → Q => Function.extend e x (fun _ => d)
  have he : broadcast d (w ∘ e) K = pull (broadcast d w K)
      (J := fun _ => B → Q) (fun _ => L) := by
    funext x
    unfold pull
    rw [broadcast_value d (w ∘ e) (fun j => h (e j)),broadcast_value _ _ h]
    have eq : (∃ y, (fun i => view d (w ∘ e) i y) = x) ↔
        ∃ y, (fun i => view d w i y) = fun i => L (x i) := by
      constructor
      · rintro ⟨y,rfl⟩
        refine ⟨L y,?_⟩
        funext i j
        by_cases hj : j ∈ Set.range e
        · obtain ⟨b,rfl⟩ := hj
          simp only [view,L,e.injective.extend_apply,Function.comp_apply]
        simp only [view,L,Function.extend_apply' _ _ j hj,ite_self]
      · rintro ⟨y,hy⟩
        refine ⟨y ∘ e,?_⟩
        funext i b
        simpa only [view,Function.comp_apply,L,e.injective.extend_apply] using congrFun (congrFun hy i) (e b)
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact (h₂ (eq.mp h₁)).elim
    · exact (h₁ (eq.mpr h₂)).elim
    · rfl
  rw [he]
  exact ⟨rank_pull _ _,asymptotic_pull _ _⟩

theorem count_true {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
        Fintype.card {a // P a} = ∑ a, if P a then 1 else 0 := by
      rw [Finset.sum_boole,Fintype.card_subtype,Nat.cast_id]

theorem broadcast_volume_double [Nonempty ι] [DecidableEq M] (K : Type*) [Field K] (d : Q) (w : M → ι → Prop)
    (h : ∀ j i, ∃ k, w j k ∧ k ≠ i) :
    (Fintype.card Q : ℝ) ^ (Fintype.card M * 2) ≤
      asymptoticRank (broadcast d w K) ^ Fintype.card ι := by
  have hQ : Nonempty Q := ⟨d⟩
  have ha : Fintype.card M * 2 ≤ ∑ i, Fintype.card {j // w j i} := by
    have h' (j : M) : 2 ≤ Fintype.card {i // w j i} := by
      obtain ⟨k,hk,_⟩ := h j (Classical.arbitrary ι)
      obtain ⟨l,hl,hne⟩ := h j k
      exact Fintype.one_lt_card_iff.mpr ⟨⟨l,hl⟩,⟨k,hk⟩,fun he => hne (congrArg Subtype.val he)⟩
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h' j)
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hh
    rw [Finset.sum_congr rfl (fun j _ => count_true (fun i => w j i))] at hh
    rw [Finset.sum_congr rfl (fun i _ => count_true (fun j => w j i))]
    rwa [Finset.sum_comm] at hh
  have hle : 1 ≤ (Fintype.card Q : ℝ) := by exact_mod_cast (Fintype.card_pos (α := Q))
  refine (pow_le_pow_right₀ hle ha).trans ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  have hh := Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun i => (Fintype.card Q : ℝ) ^ Fintype.card {j // w j i})
    (g := fun _ => asymptoticRank (broadcast d w K)) (by intros; positivity)
    (fun i _ => broadcast_lower d w K i (fun j => h j i))
  simpa only [Finset.prod_const,Finset.card_univ] using hh

theorem broadcast_volume [Nonempty ι] [DecidableEq M] (K : Type*) [Field K] (d : Q) (w : M → ι → Prop)
    (h : ∀ j i, ∃ k, w j k ∧ k ≠ i) :
    (Fintype.card Q : ℝ) ^ Fintype.card M ≤
      asymptoticRank (broadcast d w K) ^ Fintype.card ι := by
  have hQ : Nonempty Q := ⟨d⟩
  have hle : 1 ≤ (Fintype.card Q : ℝ) := by exact_mod_cast (Fintype.card_pos (α := Q))
  exact (pow_le_pow_right₀ hle (Nat.le_mul_of_pos_right _ (by decide))).trans
    (broadcast_volume_double K d w h)

end Requests
end InvariantTensorRank
