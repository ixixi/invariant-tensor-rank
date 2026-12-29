module

public import InvariantTensorRank.Probe

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {n : ℕ} {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {p : ∀ i, Sym (I i) n} {z : ∀ i, I i}
variable {s : Finset ((∀ i, I i) → ℕ)} {c : ((∀ i, I i) → ℕ) → K}
variable {X : (∀ i, Content (p i)) → K}
variable {m : (∀ i, I i) → ℕ} {u t : ℕ}

def regular (p : ∀ i, Sym (I i) n) (z : ∀ i, I i) : Prop :=
  ∀ i (x : Content (p i)),
    n / Fintype.card (I i) ≤ (Finset.univ.filter fun a => x.val a = z i).card

def supportBound (p : ∀ i, Sym (I i) n) (z : ∀ i, I i)
    (s : Finset ((∀ i, I i) → ℕ)) (c : ((∀ i, I i) → ℕ) → K) (u : ℕ) : Prop :=
  ∀ m ∈ s, eligible p z u m ∧ c m ≠ 0

def network (z : ∀ i, I i) (K : Type*) [Field K] (m : (∀ i, I i) → ℕ) (t : ℕ) :=
  graph K (fun a i => a i ≠ z i) m t

theorem maximal_extract (hs : supportBound p z s c u)
    (hx : X = ∑ a ∈ s, c a • diagram p z K a)
    (hm : Maximal (fun a => a ∈ s) m) {e : Tickets m × Place ι (Bits t) ↪ Fin n}
    (L : Layout p z (J := Tickets m) Sigma.fst e) :
    asymptoticRank (network z K m t) ≤ asymptoticRank X := by
  have hg := (hs m hm.1).1.2.1
  choose l hl using fun j => hg j (Classical.arbitrary ι)
  let d := fun _ : Fin t => false
  let F := extract L l d K
  obtain ⟨b,hb,he⟩ := extract_main L l d K hg (fun j => (hl j).1)
  have hy : F X = (c m * b) • network z K m t := by
    rw [hx,map_sum,Finset.sum_eq_single_of_mem m hm.1]
    · rw [map_smul,mul_smul]
      exact congrArg (fun Y => c m • Y) he
    intro a ha hne
    have h0 : F (diagram p z K a) = 0 := by
      apply extract_zero L l d K hg (fun j => (hl j).1) _ (hs _ ha).1.2.1
      intro tag htag
      have hle := complete_le htag
      exact hne (le_antisymm (hm.2 ha hle) hle)
    rw [map_smul,h0,smul_zero]
  have hu : asymptoticRank (F X) ≤ asymptoticRank X := localMap_asymptotic X (probe L l d K)
  have h := (asymptotic_smul (F X) (c m * b)⁻¹).trans hu
  rwa [hy,inv_smul_smul₀ (mul_ne_zero (hs m hm.1).2 hb)] at h

theorem network_mono (K : Type*) [Field K] {m' : (∀ i, I i) → ℕ} (h : m ≤ m')
    (hg : shared z (M := Tickets m') Sigma.fst) (t : ℕ) :
    asymptoticRank (network z K m t) ≤ asymptoticRank (network z K m' t) := by
  let f : Tickets m → Tickets m' := fun j => ⟨j.1,Fin.castLE (h j.1) j.2⟩
  have hf : Function.Injective f := by
    rintro ⟨a,i⟩ ⟨b,j⟩ he
    have hab : a = b := congrArg Sigma.fst he
    subst b
    have he' : (i : ℕ) = (j : ℕ) := congrArg (fun k : Tickets m' => k.2.val) he
    rw [Fin.ext he']
  let e : Tickets m ↪ Tickets m' := ⟨f,hf⟩
  let w := fun (j : Tickets m') i => j.1 i ≠ z i
  have he : w ∘ e = (fun (j : Tickets m) i => j.1 i ≠ z i) := rfl
  have hh := broadcast_mono K (fun _ : Fin t => false) w
    (fun j => by obtain ⟨i,hi,_⟩ := hg j (Classical.arbitrary ι); exact ⟨i,hi⟩) e
  rw [he] at hh
  unfold network graph
  exact hh.2

theorem extraction [∀ i, Nonempty (I i)] (hz : regular p z) (hs : supportBound p z s c u)
    (hx : X = ∑ a ∈ s, c a • diagram p z K a)
    (hn : ∀ i, u * (2^t * 2^Fintype.card ι) * Fintype.card (I i) ≤ n)
    (hm : m ∈ s) : asymptoticRank (network z K m t) ≤ asymptoticRank X := by
  obtain ⟨b,hb,hmax⟩ := s.exists_le_maximal hm
  refine (network_mono K hb (hs b hmax.1).1.2.1 t).trans ?_
  obtain ⟨x,f,hf⟩ := (hs b hmax.1).1.2.2
  have hcard (i : ι) : Fintype.card (Tickets b × Place ι (Bits t)) ≤
      n / Fintype.card (I i) := by
    rw [Nat.le_div_iff_mul_le Fintype.card_pos,Fintype.card_prod,ticket_count]
    simp only [Place,Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hs b hmax.1).1.1)).trans (hn i)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    ((hcard (Classical.arbitrary ι)).trans ((Nat.div_le_self _ _).trans_eq
      (Fintype.card_fin n).symm))
  obtain ⟨L⟩ := allocate p z _ e hf (fun i => (hcard i).trans (hz i _))
    ((fun _ : Fin t => false),fun _ : ι => false)
  exact maximal_extract hs hx hmax L

end Requests
end InvariantTensorRank
