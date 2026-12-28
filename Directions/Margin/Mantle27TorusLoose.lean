module

public import Directions.Margin.Mantle27TorusMirror

/-!
# At most seventy points if the first coset is not torsion
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {A : Frame} {F : Fibre} {S : Finset (ℂ × ℂ)} {h : ℕ} {d e f D : ℂ}

def twinEquation (F : Fibre) (d e f D : ℂ) : Prop :=
  ∀ x y, F.Holds x y ↔ ((-1)*x^2+2*x+(-1))*(d*y^2+e*y+f) = D*x*y

theorem mirror_closed (heq : twinEquation F d e f D)
    {x y : ℂ} (hx : x ≠ 0) (he : F.Holds x y) : F.Holds x⁻¹ y := by
  rw [heq] at he ⊢
  field_simp
  linear_combination he

theorem close_sign (heq : twinEquation F d e f D)
    (he : ∀ p ∈ S, F.Holds p.1 p.2)
    (hx : ∀ p ∈ S, p.1 ≠ 0)
    {s t : ℂ} (hs : Sign s) (hg : ∀ p ∈ S, F.Holds (s*p.1) (t*p.2)) :
    ∀ p ∈ S ∪ S.image mirror, F.Holds p.1 p.2 ∧ F.Holds (s*p.1) (t*p.2) := by
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · exact ⟨he p hp,hg p hp⟩
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  refine ⟨mirror_closed heq (hx q hq) (he q hq),?_⟩
  have hi := mirror_closed heq (mul_ne_zero hs.ne (hx q hq)) (hg q hq)
  rcases hs with rfl|rfl <;> simpa [mirror] using hi

theorem twin_loose (hh : 0 < h)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (h₀ : A.R.eval 0 ≠ 0) (hr : A.Rigid) (hc : A.price = 8)
    (heq : twinEquation A.F d e f D)
    (hArc : Arcs S Prod.fst Prod.snd h)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2) (hn : ¬ A.F.Splits)
    (hnot : ¬ ∀ p ∈ S, p.1 ∈ Directions.roots (4*h)) : S.card ≤ 70 := by
  have hx : ∀ p ∈ S, p.1 ≠ 0 := fun p hp => unit_ne (hArc.left p hp)
  have hy : ∀ p ∈ S, p.2 ≠ 0 := fun p hp => unit_ne (hArc.right p hp)
  have hw {s t : ℂ} (hs : Sign s) :
      let U := signSet A.F S s t
      let W := U ∪ U.image mirror
      W.card = U.card*2 ∧
        ∀ p ∈ W, A.F.Holds p.1 p.2 ∧ A.F.Holds (s*p.1) (t*p.2) ∧
          p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    intro U W
    have hu : U ⊆ S := filter_subset ..
    refine ⟨mirror_double (fun p hp q hq => no_mirror hh hArc hnot p (hu hp) q (hu hq)),?_⟩
    intro p hp
    have hv := close_sign heq (fun p hp => he p (hu hp)) (fun p hp => hx p (hu hp))
      (t:=t) hs (fun _ hp => (mem_filter.mp hp).2) p hp
    refine ⟨hv.1,hv.2,?_⟩
    rcases mem_union.mp hp with hp|hp
    · exact ⟨hx p (hu hp),hy p (hu hp)⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact ⟨inv_ne_zero (hx q (hu hq)),hy q (hu hq)⟩
  have h₁ : (signSet A.F S (-1) 1).card ≤ 0 := by
    suffices signSet A.F S (-1) 1 = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hg⟩ := mem_filter.mp hp
    apply no_quarter hh hArc hnot p hp
    have ht := flip_axis (by norm_num : (-1:ℂ) ≠ 0) hD (hx p hp) (hy p hp)
      ((heq _ _).mp (he p hp)) ((heq _ _).mp (by simpa using hg))
    simpa using ht
  have h₂ : (signSet A.F S 1 (-1)).card ≤ 2 := by
    obtain ⟨hcard,hall⟩ := hw (s:=1) (t:=-1) (.inl rfl)
    have h := second_axis_card (by norm_num : (-1:ℂ) ≠ 0)
      (by norm_num : (-1:ℂ) ≠ 0) hd hf hD (b:=2) (e:=e) (.inl (by norm_num))
      (fun p hp => (hall p hp).2.2.1) (fun p hp => (hall p hp).2.2.2)
      (fun p hp => (heq _ _).mp (hall p hp).1)
      (fun p hp => (heq _ _).mp (by simpa using (hall p hp).2.1))
    omega
  have h₃ : (signSet A.F S (-1) (-1)).card ≤ 4 := by
    obtain ⟨hcard,hall⟩ := hw (s:=-1) (t:=-1) (.inr rfl)
    have h := Frame.signed_card h₀ hr hn (fun p hp => (hall p hp).1)
      (fun p hp => (hall p hp).2.2.2) (s:=-1) (t:=-1) (.inr rfl) (.inr rfl)
      (by norm_num) (fun p hp => (hall p hp).2.1)
    omega
  have h₄ := sum_signs (n:=8*A.price) h₁ h₂ h₃
    (fun _ hs => Frame.free_card hh h₀ hn (fun p hp => he p (hs hp)) (hArc.sub hs))
  omega

end Directions.Biquad
