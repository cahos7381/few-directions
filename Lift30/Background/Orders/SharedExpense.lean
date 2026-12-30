module

public import Lift30.Background.Orders.SharedDomain

/-!
# Effective costs for all exceptional antipodal orbits
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B I U : Finset ℂ} {p q x u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

theorem Layers.arc (l : Layers A B h u v) : Arc A h := ⟨l.pos,u,l.unit,l.left⟩

theorem Layers.old (l : Layers A B h u v) : Arc (crossCodes A B) h := by
  rw [l.angles]
  exact ⟨l.pos,-(u*v),by rw [norm_neg,norm_mul,l.unit,l.unit',one_mul],Subset.refl _⟩

theorem Layers.length (l : Layers A B h u v) : (crossCodes A B).card = h := by
  rw [l.angles,card_layer l.pos (neg_ne_zero.mpr (mul_ne_zero (unit_ne l.unit) (unit_ne l.unit')))]

theorem Layers.short (l : Layers A B h u v) : A.card ≤ h := by
  have h₁ := card_le_card l.left
  rwa [card_layer l.pos (unit_ne l.unit)] at h₁

theorem Layers.split (l : Layers A B h u v) (P Q : Finset ℂ) (p : ℂ) :
    SplitArc (domain P Q A B p) (2*h) := by
  refine ⟨both A,both B,l.arc.twice,l.swap.arc.twice,?_⟩
  intro x hx
  rw [domain_mem] at hx
  rw [mem_union,mem_both,mem_both]
  tauto

theorem Near.info (a : Near P Q A B n D C₀) (i : Poles (P ∪ Q) (A ∪ B) I D) (hp : p ∈ I) :
    p ∈ P ∪ Q ∧ p ≠ 0 ∧ ‖p‖ ≠ 1 := by
  obtain ⟨h₀,hp⟩ := mem_erase.mp (i.sub hp)
  exact ⟨(mem_sdiff.mp hp).1,h₀,a.main.offCurve _ hp⟩

theorem Near.cost (a : Near P Q A B n D C₀) (hp : p ∈ P ∪ Q) :
    n ≤ (domain P Q A B p).card + 2*D := by
  have := a.sizes
  rcases mem_union.mp hp with hp|hp
  · have h : B ⊆ domain P Q A B p :=
      fun _ hx => domain_mem.mpr (.inl (.inl ⟨hp,hx⟩))
    have := card_le_card h
    omega
  have h : A ⊆ domain P Q A B p :=
    fun _ hx => domain_mem.mpr (.inl (.inr ⟨hp,hx⟩))
  have := card_le_card h
  omega

theorem Near.charges (a : Near P Q A B n D C₀) (l : Layers A B h u v)
    (i : Poles (P ∪ Q) (A ∪ B) I D) (t : SplitArc U (2*h)) (hu : U ⊆ crossCodes P Q) :
    U.card + (∑ p ∈ I, (domain P Q A B p).card) ≤
      (crossCodes P Q).card + 14*I.card + 112*I.card^2 := by
  have hs : U ∪ I.biUnion (fun p => (domain P Q A B p).image (fan p)) ⊆ crossCodes P Q := by
    refine union_subset hu ?_
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    exact a.seen (a.info i hp).2.2 hx
  have f := l.split P Q
  have z (p) (hp : p ∈ I) := (a.info i hp).2
  have := allowance (domain P Q A B) 54 72 112 i.inj
    (fun p hp => (f p).lower (z p hp).1 (z p hp).2)
    (fun p hp => (f p).old t (z p hp).1 (z p hp).2)
    (fun p hp q hq => (f p).matches (f q) (z p hp).1 (z p hp).2 (z q hq).1 (z q hq).2)
  have := card_le_card hs
  omega

theorem Near.sum_cost (a : Near P Q A B n D C₀) (i : Poles (P ∪ Q) (A ∪ B) I D)
    {J : Finset ℂ} (hj : J ⊆ I) :
    J.card*n ≤ (∑ p ∈ J, (domain P Q A B p).card)+J.card*(2*D) := by
  simpa only [sum_const,smul_eq_mul,sum_add_distrib] using
    sum_le_sum (s := J) (fun _ hp => a.cost (a.info i (hj hp)).1)



theorem Near.arithmetic (a : Near P Q A B n D C₀) :
    D ≤ D^2 ∧ 100000*D^2 ≤ n := by
  have := a.two
  exact ⟨by nlinarith,roomy a.two a.big⟩

theorem Near.spare (a : Near P Q A B n D C₀) (l : Layers A B h u v)
    (t : SplitArc U (2*h)) (hu : U ⊆ crossCodes P Q) :
    U.card ≤ n+128*D^2 := by
  obtain ⟨I,i⟩ := a.poles
  have h₁ := a.charges l i t hu
  have h₂ := a.sum_cost i (Subset.refl _)
  have h₃ := a.arithmetic.1
  have h₄ := a.two
  have h₅ := i.count
  have h₆ : I.card+1 = D := by omega
  have h₇ : I.card ≤ D := by omega
  linarith only [h₁,h₂,a.limit,congrArg (· * n) h₆,h₃,h₇,Nat.pow_le_pow_left h₇ 2,
    Nat.mul_le_mul_right (2*D) h₇]

theorem Near.order (a : Near P Q A B n D C₀) (l : Layers A B h u v) :
    n ≤ h+2*D ∧ h ≤ n+128*D^2 := by
  have hf := a.spare l l.old.double.split (part a.left a.swap.left)
  rw [l.length] at hf
  have := a.sizes
  have := l.short
  omega

theorem Near.one_charge (a : Near P Q A B n D C₀) (l : Layers A B h u v)
    (i : Poles (P ∪ Q) (A ∪ B) I D) (hp : p ∈ I) :
    (domain P Q A B p).card ≤ n+128*D^2 := by
  have h₁ := a.charges l i l.old.double.split (part a.left a.swap.left)
  rw [l.length,← sum_erase_add _ _ hp] at h₁
  have h₂ := a.sum_cost i (erase_subset p I)
  have h₃ := a.arithmetic.1
  have h₄ := a.two
  have h₅ := i.count
  have h₆ := card_erase_add_one hp
  have h₇ : (I.erase p).card+2 = D := by omega
  have h₈ : I.card ≤ D := by omega
  linarith only [h₁,h₂,h₆,a.limit,(a.order l).1,congrArg (· * n) h₇,h₃,h₈,
    Nat.pow_le_pow_left h₈ 2,congrArg (· * (2*D)) h₆, Nat.mul_le_mul_right (2*D) h₈,
    Nat.mul_le_mul_right 2 h₈, h₄]

theorem Near.cap (a : Near P Q A B n D C₀) (l : Layers A B h u v)
    (hp : p ∈ P ∪ Q) (h₀ : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (domain P Q A B p).card ≤ n+128*D^2 := by
  obtain ⟨I,i⟩ := a.poles
  have he := mem_erase.mpr ⟨h₀,mem_sdiff.mpr ⟨hp,fun h => ho (a.main.onCurve _ h)⟩⟩
  rcases i.cover _ he with ht|ht
  · exact a.one_charge l i ht
  have h : domain P Q A B (-p) = negs (domain P Q A B p) := by
    ext x
    rw [domain_neg,mem_negs]
  have := a.one_charge l i ht
  rwa [h,negs_size] at this

end Duo

end Directions
