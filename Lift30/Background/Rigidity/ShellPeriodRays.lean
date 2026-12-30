module

public import Lift30.Background.Rigidity.ShellPeriodBoundary

/-!
# Completing two specified inverse pairs to the four pairs of the shell
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B T V : Finset G}
  {x y z a b c : G} {n k l p i j N r : ℕ}
variable {f g : FieldFn G}
variable {u v : FieldFn G} {C : Set (Grid r)}
variable {d : G}

def paired (A : Finset G) := ∀ y∈A, y⁻¹∈A

def pairSum (a : G) (u : FieldFn G) := u a+u a⁻¹

theorem add_pair (s : ShellSet V) (hs : A⊆V) (hi : paired A) (ha : a∈V) (hn : a∉A) :
    ∃ B : Finset G, B⊆V ∧ paired B ∧ B.card=A.card+2 ∧
    ∀ u : FieldFn G, ∑ x∈B, u x=pairSum a u+∑ x∈A, u x := by
  have ht : a⁻¹∉A := fun he => hn (by simpa using hi _ he)
  have hu : a∉insert a⁻¹ A := by rw [mem_insert];exact not_or.mpr ⟨s.distinct ha,hn⟩
  refine ⟨insert a (insert a⁻¹ A),insert_subset ha (insert_subset (s.inv ha) hs),?_,?_,?_⟩
  · intro y hy
    rw [mem_insert,mem_insert] at hy ⊢
    rcases hy with rfl|rfl|hh
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (inv_inv _)
    exact Or.inr (Or.inr (hi _ hh))
  · rw [card_insert_of_notMem hu,card_insert_of_notMem ht]
  · intro u
    rw [sum_insert hu,sum_insert ht,pairSum,add_assoc]

structure Four (V : Finset G) (a b c d : G) : Prop where
  first : a∈V
  next : b∈V
  third : c∈V
  last : d∈V
  sum : ∀ u : FieldFn G, ∑ x∈V, u x=pairSum a u+pairSum b u+pairSum c u+pairSum d u

theorem complete (s : ShellSet V) (hc : V.card=8) (ha : a∈V) (hb : b∈V)
    (hn : a≠b) (hm : a≠b⁻¹) : ∃ c d, Four V a b c d := by
  have hu : paired {b,b⁻¹} := by
    intro y hy
    rw [mem_insert,mem_singleton] at hy ⊢
    rcases hy with rfl|rfl <;> simp
  have ht : ({b,b⁻¹}:Finset G)⊆V :=
    insert_subset hb (singleton_subset_iff.mpr (s.inv hb))
  obtain ⟨A,hA,hA',hl,he⟩ := add_pair s ht hu ha (by simp [hn,hm])
  rw [card_pair (s.distinct hb)] at hl
  obtain ⟨c,hc',hcA⟩ := exists_mem_notMem_of_card_lt_card (show A.card<V.card by omega)
  obtain ⟨B,hB,hB',hk,hf⟩ := add_pair s hA hA' hc' hcA
  obtain ⟨d,hd,hdB⟩ := exists_mem_notMem_of_card_lt_card (show B.card<V.card by omega)
  obtain ⟨W,hW,-,hw,hg⟩ := add_pair s hB hB' hd hdB
  have hw' := eq_of_subset_of_card_le hW (by omega)
  refine ⟨c,d,ha,hb,hc',hd,fun u => ?_⟩
  rw [hw'] at hg
  rw [hg,hf,he,sum_pair (s.distinct hb)]
  unfold pairSum
  ring

omit [DecidableEq G] in
theorem fold_pairs (j : Four V a b c d) (hg : ∀ x, ∀ {z}, z∈V → g (x/z^10)=g x) (x : G) :
    scan V 5 g x=2*(g (x/a^5)+g (x/b^5)+g (x/c^5)+g (x/d^5)) := by
  have hv (z) (hz : z∈V) : g (x/(z⁻¹)^5)=g (x/z^5) := by
    rw [inv_pow,div_inv_eq_mul,←hg (x*z^5) hz,show (10:ℕ)=5+5 by decide,pow_add,
      div_mul_eq_div_div,mul_div_cancel_right]
  rw [scan_apply,j.sum]
  simp only [pairSum,hv _ j.first,hv _ j.next,hv _ j.third,hv _ j.last]
  ring

variable (s : ShellSet V) (h : Perfect (restricted V) f)
include s h

theorem count_five (x : G) :
    scan V 5 (scan V 5 f) x=2*scan (restricted V) 5 f x+14*f x := by
  have he := s.row (fun z => f (x/z^5))
  have ht := scan_apply V 10 f x
  rw [sum_eq_card_nsmul (b:=f x) (fun z hz => period_ten s h x hz),nsmul_eq_mul] at ht
  rw [(shell_limit s h).1] at ht he
  rw [scan_apply,show (10:ℕ)=2*5 by decide] at ht
  simp only [scan_apply,pow_mul,sq,mul_pow,div_mul_eq_div_div,one_pow,div_one] at ht he ⊢
  omega

theorem divisible (x : G) : (5:ℤ)∣scan (restricted V) 5 f x := by
  have ht := prime_scan (restricted V) 1 Nat.prime_five f x
  rw [show 5=4+1 by decide,scan_power _ _ _ _ h.eqn,(shell_limit s h).2] at ht
  unfold Int.ModEq at ht
  norm_num at ht
  omega

end Shell.Flow

end Directions
