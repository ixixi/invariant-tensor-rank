module

public import InvariantTensorRank.Hypercube

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor

open Word
variable {ι K : Type*} [Field K] [DecidableEq ι] {n : ℕ}
variable {I : ι → Type*} {p : ∀ i, Sym (I i) n}

def localTests (K : Type*) [Field K] (p : ∀ i, Sym (I i) n) (t : ℕ) :
    Submodule K ((∀ i, Content (p i)) → K) :=
  Submodule.span K {X | ∃ s : Finset (Fin n), s.card ≤ t ∧
    ∀ x y : ∀ i, Content (p i), (∀ i, ∀ a ∈ s, (x i).val a = (y i).val a) → X x = X y}

omit [DecidableEq ι] in
theorem local_mul {X : (∀ i, Content (p i)) → K} {t u : ℕ} {i : ι}
    {w : Content (p i) → K} (hX : X ∈ localTests K p t) (hw : w ∈ pinned K (p i) u) :
    (fun x => X x * w (x i)) ∈ localTests K p (t+u) := by
  unfold localTests at hX
  unfold pinned at hw
  let W := localTests K p (t+u)
  induction hX using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨s,hs,hY⟩ := hY
    induction hw using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨r,hr,hv⟩ := hv
      refine Submodule.subset_span ⟨s ∪ r,(Finset.card_union_le _ _).trans (Nat.add_le_add hs hr),
        fun x y h => ?_⟩
      change Y x * v (x i) = Y y * v (y i)
      rw [hY x y (fun j a ha => h j a (Finset.mem_union_left _ ha)),
        hv (x i) (y i) (fun a ha => h i a (Finset.mem_union_right _ ha))]
    | zero => simp only [Pi.zero_apply,mul_zero]; exact W.zero_mem
    | add a b _ _ ha hb =>
      simp only [Pi.add_apply,mul_add]
      exact W.add_mem ha hb
    | smul c a _ ha =>
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c]
      exact W.smul_mem c ha
  | zero => simp only [Pi.zero_apply,zero_mul]; exact W.zero_mem
  | add a b _ _ ha hb =>
    simp only [Pi.add_apply,add_mul]
    exact W.add_mem ha hb
  | smul c a _ ha =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact W.smul_mem c ha

variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem local_rec (t : ι → ℕ) (s : Finset ι) (X : (∀ i, Content (p i)) → K)
    (h : ∀ i ∈ s, rows X i ≤ pinned K (p i) (t i))
    (hs : ∀ x y, (∀ i ∈ s, x i = y i) → X x = X y) :
    X ∈ localTests K p (∑ i ∈ s, t i) := by
  induction s using Finset.induction_on generalizing X with
  | empty =>
    exact Submodule.subset_span ⟨∅,Nat.zero_le _,fun x y _ => hs x y (by simp)⟩
  | @insert i s hi ih =>
    obtain ⟨r,c,_,hinj,hsurj⟩ := pivot_map (rows X i)
    choose v hv using fun j : Fin r => hsurj (fun k => if k = j then 1 else 0)
    have hval (j k : Fin r) : (v j).val (c k) = if k = j then 1 else 0 := congrFun (hv j) k
    let Y := fun (j : Fin r) (x : ∀ i, Content (p i)) => X (Function.update x i (c j))
    have he : X = ∑ j, fun x => Y j x * (v j).val (x i) := by
      funext x
      let z := ∑ j, Y j x • (v j).val
      have hz : z ∈ rows X i := Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (v j).property)
      have hx : row X i x ∈ rows X i := Submodule.subset_span ⟨x,rfl⟩
      have hlin : row X i x = z := by
        apply congrArg Subtype.val (show (⟨_,hx⟩ : rows X i) = ⟨_,hz⟩ from hinj ?_)
        funext k
        simp [z,Finset.sum_apply,hval,Y,row]
      simpa only [z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,row,Function.update_eq_self]
        using congrFun hlin (x i)
    have hy (j : Fin r) : Y j ∈ localTests K p (∑ a ∈ s, t a) := by
      refine ih _ (fun a ha => ?_) (fun x y e => ?_)
      · apply Submodule.span_le.mpr
        rintro _ ⟨x,rfl⟩
        have hai : a ≠ i := by rintro rfl; contradiction
        apply h a (Finset.mem_insert_of_mem ha)
        refine Submodule.subset_span ⟨Function.update x i (c j),?_⟩
        funext z
        simp only [row,Y]
        rw [Function.update_comm hai]
      apply hs
      intro a ha
      rcases Finset.mem_insert.mp ha with h'|h'
      · subst a; simp
      have hai : a ≠ i := by rintro rfl; contradiction
      rw [Function.update_of_ne hai, Function.update_of_ne hai,e _ h']
    rw [he,Finset.sum_insert hi,add_comm]
    exact Submodule.sum_mem _ fun j _ => local_mul (hy j)
      (h i (Finset.mem_insert_self _ _) (v j).property)

variable [Fintype ι]

theorem locality [∀ i, Nonempty (I i)] [CharZero K]
    {X : (∀ i, Content (p i)) → K} (h : contentInvariant p X)
    {r : ℕ} (hr : asymptoticRank X < 2^r) :
    X ∈ localTests K p (∑ i, 4 * Fintype.card (I i) * r) :=
  local_rec _ _ X (fun i _ => rows_pinned h hr i)
    (fun _ _ he => congrArg X (funext fun i => he i (Finset.mem_univ _)))

end Tensor
end InvariantTensorRank
