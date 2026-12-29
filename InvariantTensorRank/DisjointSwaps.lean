module

public import InvariantTensorRank.Hypercube

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor
open Word Equiv

variable {ι K J : Type*} [Field K] [DecidableEq ι] {n : ℕ}
variable {I : ι → Type*} (p : ∀ i, Sym (I i) n)
variable (g : J → ι) (a b : J → Fin n)

def moveColumn (j : J) (x : ∀ i, Content (p i)) : ∀ i, Content (p i) :=
  Function.update x (g j) (act (p (g j)) (swap (a j) (b j)) (x (g j)))

def alternating (X : (∀ i, Content (p i)) → K) (s : List J) :
    (∀ i, Content (p i)) → K :=
  s.foldr (fun j Y x => Y x - Y (moveColumn p g a b j x)) X

variable {p} {X : (∀ i, Content (p i)) → K}

theorem alternating_row (h : contentInvariant p X) (i : ι)
    (s : List J) (x : ∀ i, Content (p i)) :
    row (alternating p g a b X s) i x ∈ rows X i := by
  induction s generalizing x with
  | nil => exact Submodule.subset_span ⟨x,rfl⟩
  | cons j s ih =>
    let Z := alternating p g a b X s
    change row Z i x - row (Z ∘ moveColumn p g a b j) i x ∈ _
    apply (rows X i).sub_mem (ih x)
    by_cases hi : g j = i
    · have he : row (Z ∘ moveColumn p g a b j) i x =
          row Z i x ∘ act (p i) (swap (a j) (b j)) := by
        subst i
        funext y
        simp only [row,Function.comp_apply,moveColumn,Function.update_self,Function.update_idem]
      rw [he]
      exact rows_stable h i _ (ih x) _
    have he : row (Z ∘ moveColumn p g a b j) i x =
        row Z i (moveColumn p g a b j x) := by
      funext y
      simp only [row,Function.comp_apply,moveColumn,Function.update_of_ne hi]
      rw [Function.update_comm hi]
    rw [he]
    exact ih _

theorem alternating_zero (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (s : List J) (j : J) (hj : j ∈ s)
    (x : ∀ i, Content (p i)) (hx : (x (g j)).val (a j) = (x (g j)).val (b j)) :
    alternating p g a b X s x = 0 := by
  induction s generalizing x with
  | nil => simp at hj
  | cons k s ih =>
    change alternating p g a b X s x - alternating p g a b X s (moveColumn p g a b k x) = 0
    by_cases h : k = j
    · subst k
      have he : act (p (g j)) (swap (a j) (b j)) (x (g j)) = x (g j) := by
        apply Subtype.ext
        funext i
        change (x (g j)).val (swap (a j) (b j) i) = _
        simp only [swap_apply_def]
        split_ifs with hi hi
        · rw [hi,hx]
        · rw [hi,hx]
        · rfl
      rw [moveColumn,he,Function.update_eq_self,sub_self]
    have hs := (List.mem_cons.mp hj).resolve_left (Ne.symm h)
    have hy : ((moveColumn p g a b k x) (g j)).val (a j) =
        ((moveColumn p g a b k x) (g j)).val (b j) := by
      unfold moveColumn
      by_cases he : g k = g j
      · have ht (i : ι) (h : i = g j) : (Function.update x i (act (p i) (swap (a k) (b k)) (x i))) (g j) = act (p (g j)) (swap (a k) (b k)) (x (g j)) := by
          subst i; rw [Function.update_self]
        rw [ht _ he]
        change (x (g j)).val (swap (a k) (b k) (a j)) = (x (g j)).val (swap (a k) (b k) (b j))
        rwa [swap_apply_of_ne_of_ne (ha.ne (Ne.symm h)) (hab j k),
          swap_apply_of_ne_of_ne (hab k j).symm (hb.ne (Ne.symm h))]
      rw [Function.update_of_ne (Ne.symm he)]
      exact hx
    rw [ih hs x hx,ih hs _ hy,sub_self]

variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem row_low_zero (h : contentInvariant p X) (i : ι) [Nonempty (I i)] {r : ℕ}
    (hr : Module.finrank K (rows X i) < 2^r)
    {w : Content (p i) → K} (hw : w ∈ rows X i)
    {a b : Fin (Fintype.card (I i) * (2*r)) → Fin n}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ j k, a j ≠ b k)
    (hz : ∀ y : Content (p i), ∀ j, y.val (a j) = y.val (b j) → w y = 0) :
    w = 0 := by
  classical
  by_contra hn
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  obtain ⟨v,hv⟩ := Fintype.exists_le_card_fiber_of_mul_le_card
    (fun j => x.val (a j)) (n := 2*r) (by rw [Fintype.card_fin])
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Bool × Fin r) ≤ Fintype.card {j // x.val (a j) = v} by
      rw [Fintype.card_subtype,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
      exact hv)
  let f := fun z i => (e (z,i)).val
  have hf (z) : Function.Injective (f z) := fun i j he =>
    congrArg Prod.snd (e.injective (Subtype.ext he))
  have hne (i j) : f false i ≠ f true j :=
    fun he => Bool.false_ne_true (congrArg Prod.fst (e.injective (Subtype.ext he)))
  apply hr.not_ge
  exact diagonal (rows_stable h i) hw x hx (a := a ∘ f false) (hb.comp (hf false))
    (ha.comp (hf true)) (fun _ _ => hab _ _) (fun i j e => hne i j (ha e))
    (fun _ _ => (hab _ _).symm) (fun i => (e (false,i)).property.trans (e (true,i)).property.symm)
    (fun y j => hz y (f false j))


/-- Low one-leg flattening ranks annihilate all sufficiently long products
of swap differences on disjoint positions. The order may repeat swaps. -/
theorem disjoint_swaps [Fintype ι] [Nonempty ι] [∀ i, Nonempty (I i)] [Fintype J]
    (h : contentInvariant p X) {r : ℕ}
    (hr : ∀ i, Module.finrank K (rows X i) < 2^r)
    (hbnd : (∑ i, Fintype.card (I i) * (2*r)) ≤ Fintype.card J)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (s : List J) (hs : ∀ j, j ∈ s) : alternating p g a b X s = 0 := by
  classical
  have hex : ∃ i, Fintype.card (I i) * (2*r) ≤ Fintype.card {j // g j = i} := by
    by_contra! hn
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hn i)
    simp_rw [Fintype.card_subtype] at hsum
    rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := g)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.card_univ] at hsum
    exact hbnd.not_gt hsum
  obtain ⟨i,hi⟩ := hex
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show
    Fintype.card (Fin (Fintype.card (I i) * (2*r))) ≤ Fintype.card {j // g j = i} by
      rwa [Fintype.card_fin])
  let f := fun j => (e j).val
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  funext x
  have hz : row (alternating p g a b X s) i x = 0 := by
    refine row_low_zero h i (hr i) (alternating_row g a b h i s x) (ha.comp hf)
      (hb.comp hf) (fun _ _ => hab _ _) ?_
    intro y j hj
    apply alternating_zero g a b ha hb hab s (f j) (hs _)
    have he : g (f j) = i := (e j).property
    rw [he]
    rw [Function.update_self]
    exact hj
  simpa only [row,Function.update_eq_self,Pi.zero_apply] using congrFun hz (x i)

end Tensor
end InvariantTensorRank
