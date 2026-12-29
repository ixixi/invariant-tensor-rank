module

public import InvariantTensorRank.Locality
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests

open Equiv Word Tensor
variable {K A ι M : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype M]
variable {I : ι → Type*} [∀ i, DecidableEq (I i)] {n : ℕ}

/-- The reference letter denotes the absence of a request. -/
def test (K : Type*) [Field K] [DecidableEq A] (z g x : A) : K :=
  if g = z ∨ g = x then 1 else 0

def coeff (K : Type*) [Field K] [DecidableEq A] (z t g : A) : K :=
  if g = t then 1 else if t = z then -1 else 0

theorem delta [Fintype A] [DecidableEq A] (z t x : A) :
    (∑ g, coeff K z t g * test K z g x) = if x = t then 1 else 0 := by
  by_cases ht : t = z
  · subst t
    by_cases hx : x = z
    · subst x; simp [test,coeff]
    have he (g : A) : coeff K z z g * test K z g x =
        (if g = z then 1 else 0) - (if g = x then 1 else 0) := by
      by_cases h : g = z
      · subst g; simp [test,coeff,Ne.symm hx]
      by_cases h' : g = x <;> simp [test,coeff,h,h',hx]
    simp [he,Finset.sum_sub_distrib,hx]
  rw [Finset.sum_eq_single t]
  · simp [coeff,test,ht,eq_comm (a := t) (b := x)]
  · intro g _ hne; simp [coeff,ht,hne]
  · simp

def mark (K : Type*) [Field K] (z g x : ∀ i, I i) : K :=
  ∏ i, test K (z i) (g i) (x i)

def weight (K : Type*) [Field K] (z t g : ∀ i, I i) : K :=
  ∏ i, coeff K (z i) (t i) (g i)

theorem letter [∀ i, Fintype (I i)] (z t x : ∀ i, I i) :
    (∑ g, weight K z t g * mark K z g x) = if x = t then 1 else 0 := by
  simp only [weight,mark,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i g => coeff K (z i) (t i) g * test K (z i) g (x i))]
  simp [delta,Finset.prod_boole,← funext_iff]

variable (p : ∀ i, Sym (I i) n) (z : ∀ i, I i)

def read (x : ∀ i, Content (p i)) (a : Fin n) : ∀ i, I i := fun i => (x i).val a

def placed (K : Type*) [Field K] (g : M → ∀ i, I i) (f : M → Fin n)
    (x : ∀ i, Content (p i)) : K :=
  ∏ j, mark K z (g j) (read p x (f j))

def distinct (K : Type*) [Field K] (g : M → ∀ i, I i) : (∀ i, Content (p i)) → K :=
  ∑ f : M ↪ Fin n, placed p z K g f

def symmetrize (X : (∀ i, Content (p i)) → K) (x : ∀ i, Content (p i)) : K :=
  ∑ σ : Perm (Fin n), X (fun i => act _ σ (x i))

omit [DecidableEq ι] in
theorem symmetrize_placed (g : M → ∀ i, I i) (f : M ↪ Fin n) :
    Fintype.card (M ↪ Fin n) • symmetrize p (placed p z K g f) =
      Fintype.card (Perm (Fin n)) • distinct p z K g := by
  classical
  funext x
  let P := fun e : M ↪ Fin n => placed p z K g e x
  let shift := fun (σ : Perm (Fin n)) (e : M ↪ Fin n) => e.trans σ.toEmbedding
  have he (e : M ↪ Fin n) : symmetrize p (placed p z K g f) x = ∑ σ, P (shift σ e) := by
    obtain ⟨τ,hτ⟩ := Perm.exists_extending_pair e f e.injective f.injective
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
    change (∏ j, mark K z (g j) (read p x (σ (f j)))) =
      ∏ j, mark K z (g j) (read p x (σ (τ (e j))))
    simp only [hτ]
  have hσ (σ : Perm (Fin n)) : ∑ e, P (shift σ e) = distinct p z K g x := by
    let E : Perm (M ↪ Fin n) := ⟨shift σ,shift σ.symm,fun e => Function.Embedding.ext
      (by intro; simp [shift]),fun e => Function.Embedding.ext (by intro; simp [shift])⟩
    simp only [distinct,Finset.sum_apply]
    exact Equiv.sum_comp E P
  simp only [Pi.smul_apply]
  rw [← Finset.card_univ,← Finset.sum_const]
  rw [Finset.sum_congr rfl (fun e _ => he e),Finset.sum_comm]
  simp only [hσ,Finset.sum_const,Finset.card_univ]

def average : ((∀ i, Content (p i)) → K) →ₗ[K] ((∀ i, Content (p i)) → K) where
  toFun := symmetrize p
  map_add' _ _ := by ext; simp [symmetrize,Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [symmetrize,Finset.mul_sum]

theorem grid_delta [DecidableEq M] [∀ i, Fintype (I i)] (t : M → ∀ i, I i)
    (e : M ↪ Fin n) (x : ∀ i, Content (p i)) :
    (∑ g, (∏ j, weight K z (t j) (g j)) * placed p z K (M := M) g e x) =
      if (fun j => read p x (e j)) = t then 1 else 0 := by
  simp only [placed,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j g => weight K z (t j) g * mark K z g (read p x (e j)))]
  simp only [letter,Finset.prod_boole,Finset.mem_univ,true_implies]
  exact if_congr (funext_iff.symm) rfl rfl

theorem orbit [CharZero K] [∀ i, Fintype (I i)] {u : ℕ}
    (W : Submodule K ((∀ i, Content (p i)) → K))
    (hw : ∀ s : Finset (Fin n), s.card ≤ u → ∀ g : s → ∀ i, I i, distinct p z K g ∈ W)
    {X : (∀ i, Content (p i)) → K} (h : contentInvariant p X)
    (ht : X ∈ localTests K p u) : X ∈ W := by
  classical
  have ha : (average p) X = (Fintype.card (Perm (Fin n)) : K) • X := by
    ext x
    change symmetrize p X x = _
    simp [symmetrize,h _ _,nsmul_eq_mul]
  suffices average p X ∈ W by
    rw [ha] at this
    exact (W.smul_mem_iff (show (Fintype.card (Perm (Fin n)) : K) ≠ 0 by
      exact_mod_cast Fintype.card_ne_zero)).mp this
  clear h ha
  unfold localTests at ht
  induction ht using Submodule.span_induction with
  | zero => rw [map_zero]; exact W.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact W.add_mem ha hb
  | smul _ _ _ ha => rw [map_smul]; exact W.smul_mem _ ha
  | mem Y hY =>
    obtain ⟨s,hs,hY⟩ := hY
    let e : s ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
    let F := fun x j => read p x (e j)
    have hf : Function.FactorsThrough Y F := fun x y he =>
      hY x y (fun i a ha => congrFun (congrFun he ⟨a,ha⟩) i)
    obtain ⟨b,hb⟩ := (Function.factorsThrough_iff _).mp hf
    have hd (g : s → ∀ i, I i) : average p (placed p z K g e) ∈ W := by
      have : Nonempty (s ↪ Fin n) := ⟨e⟩
      have h' := W.smul_mem (Fintype.card (Perm (Fin n)) : K) (hw s hs g)
      rw [Nat.cast_smul_eq_nsmul,← symmetrize_placed p z g e,← Nat.cast_smul_eq_nsmul K] at h'
      exact (W.smul_mem_iff (show (Fintype.card (s ↪ Fin n) : K) ≠ 0 by
        exact_mod_cast Fintype.card_ne_zero)).mp h'
    have he : Y = ∑ t, b t • (∑ g : s → ∀ i, I i,
        (∏ j, weight K z (t j) (g j)) • placed p z K g e) := by
      ext x
      rw [hb]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,grid_delta]
      simp [F]
    rw [he,map_sum]
    refine W.sum_mem fun t _ => ?_
    rw [map_smul,map_sum]
    refine W.smul_mem _ (W.sum_mem (fun g _ => ?_))
    rw [map_smul]
    exact W.smul_mem _ (hd g)

end Requests
end InvariantTensorRank
