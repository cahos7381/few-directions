/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichStraight

/-!
# A line bound from finite incidence classes at typical nearby pairs
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open _root_.Directions.BandGap.Lift.Incidence Filter Function
open Directions.LatticeGap

variable {P : Finset ℂ} {Q F : ℤ → ℂ} {g : ℤ → ℤ → ℤ}
  {S X U Y Z E : Finset ℤ} {K n L m N H C B J A : ℕ} {x a b d e i j : ℤ}
  {v u z τ c : ℤ → ℝ} {δ : ℝ}

abbrev Relation := ℤ → ℤ → ℤ → Prop

/-- A bounded gap at rank x witnesses an incidence class reaching beyond L. -/
def remoteClass (R : Relation) (K L : ℕ) (x : ℤ) :=
  ∃ d ∈ Tail.axis K, ∃ e : ℤ, e ∉ Tail.axis L ∧ R x (x+d) (x+e)

/-- At most a negligible fraction of roots sees a remote class. -/
def TightClasses (R : Relation) :=
  ∀ K q : ℕ, ∃ L, ∀ᶠ n in atTop, q*((Tail.axis n).filter (remoteClass R K L)).card < n

/-- True collinearities in a drawing on S come from the incidence classes. -/
def Trace (R : Relation) (S : Finset ℤ) (Q : ℤ → ℂ) :=
  ∀ ⦃i j k⦄, i ∈ S → j ∈ S → k ∈ S → i ≠ j → i ≠ k →
    code (Q j-Q i) = code (Q k-Q i) → R i j k

variable {R : Relation} {D : Finset ℂ}

theorem class_span (hi : Set.InjOn Q ↑S) (ht : Trace R S Q) (hs : D ⊆ S.image Q)
    (hc : Collinear ℝ (D : Set ℂ))
    (hx : x ∈ S) (hj : j ∈ S) (h₁ : Q x ∈ D) (h₂ : Q j ∈ D) (hne : Q x ≠ Q j)
    (hty : ¬remoteClass R K L x) (hjx : j-x ∈ Tail.axis K) :
    D.card ≤ 2*L+1 := by
  have hsub : D ⊆ (Tail.axis L).image fun e => Q (x+e) := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (hs hp)
    refine mem_image.mpr ⟨k-x,?_,by rw [add_sub_cancel]⟩
    by_cases he : x = k
    · rw [← he,Tail.axis,mem_Icc]
      omega
    by_contra hh
    apply hty
    refine ⟨j-x,hjx,k-x,hh,?_⟩
    rw [add_sub_cancel,add_sub_cancel]
    refine ht hx hj hk (ne_of_apply_ne _ hne) he ?_
    have hk' : Q x ≠ Q k := fun h => he (hi hx hk h)
    apply (collinear_iff_code hne hk').mp
    apply hc.subset
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  exact (card_le_card hsub).trans (card_image_le.trans_eq (Tail.size_axis L))

theorem spaced_class (hi : Set.InjOn Q ↑S) (ht : Trace R S Q)
    (hS : S ⊆ Tail.axis n) (hs : D ⊆ S.image Q) (hc : Collinear ℝ (D : Set ℂ))
    (hL : 2*L+1 < D.card) (K : ℕ) :
    (D \ (((Tail.axis n).filter (remoteClass R K L)).image Q)).card*K ≤ 2*(n+K)+1 := by
  let f := invFunOn Q (↑S : Set ℤ)
  have ha {a : ℂ} (h : a ∈ D) : f a ∈ S ∧ Q (f a) = a := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hs h)
    rw [show f (Q x) = x from hi.leftInvOn_invFunOn hx]
    exact ⟨hx,rfl⟩
  apply spaced (f:=f) (fun a h => hS (ha (mem_sdiff.mp h).1).1)
  intro a h b h' hh
  obtain ⟨ha',hbad⟩ := mem_sdiff.mp h
  have hb := (mem_sdiff.mp h').1
  obtain ⟨hx,hx'⟩ := ha ha'
  obtain ⟨hj,hj'⟩ := ha hb
  by_contra! he
  apply hL.not_ge
  apply class_span hi ht hs hc hx hj (by rwa [hx']) (by rwa [hj']) (by rwa [hx',hj']) _ hh
  intro hp
  exact hbad (mem_image.mpr ⟨_,mem_filter.mpr ⟨hS hx,hp⟩,hx'⟩)

theorem TightClasses.lines (hr : TightClasses R) (q : ℕ) :
    ∀ᶠ n in atTop, ∀ {S : Finset ℤ} {Q : ℤ → ℂ}, S ⊆ Tail.axis n →
      Set.InjOn Q ↑S → Trace R S Q → LineBound (S.image Q) (n/(q+1)) := by
  let k := 8*(q+1)
  obtain ⟨L,hL⟩ := hr k k
  filter_upwards [hL,eventually_ge_atTop ((2*L+1)*(q+1)),eventually_ge_atTop (2*k+1)]
    with n hb hn ht S Q hs hi htrace D hd hc
  rw [Nat.le_div_iff_mul_le (by omega)]
  by_cases h : D.card ≤ 2*L+1
  · exact (Nat.mul_le_mul_right _ h).trans hn
  let Z := (Tail.axis n).filter (remoteClass R k L)
  have h₁ := spaced_class hi htrace hs hd hc (lt_of_not_ge h) k
  have h₂ : D.card ≤ (D \ Z.image Q).card + Z.card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _)
  have h₃ := Nat.mul_le_mul_right k h₂
  change k*Z.card < n at hb
  change (D \ Z.image Q).card*k ≤ 2*(n+k)+1 at h₁
  unfold k at h₁ h₃ hb ht
  linarith only [h₁,h₃,hb,ht]

end Directions.BandGap.Lift.Rich
