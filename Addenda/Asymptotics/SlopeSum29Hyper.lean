module

public import Addenda.Asymptotics.SlopeSum29Off
public import Directions.Occupancy.PairGrid

/-!
# Translates of a fixed rectangular hyperbola

Two distinct sample points determine at most two translates. A two-sample
grid count then bounds the number of translates having many hits.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.SlopeSum

open scoped Classical Pointwise

open BandGap.Escape28.Clock BandGap.Escape28.Clock.Focus

variable {S T A B U V X Y F : Finset ℝ} {x y a b t u v g : ℝ}
    {L K M N n r q C H R i j : ℕ}


def branch (k : ℝ) (z p : Pt) := (p.1-z.1)*(p.2-z.2) = k

variable {k : ℝ} {z w p d : Pt}

theorem branch.fst (h : branch k z p) (hk : k ≠ 0) : p.1-z.1 ≠ 0 :=
  left_ne_zero_of_mul (ne_of_eq_of_ne h hk)

theorem branch.ordered (hk : k ≠ 0) (z : Pt) : Orderable (branch k z) := by
  apply orderable_of_quadratic (u:=⟨0,z.2,k-z.2*z.1⟩) (v:=⟨0,1,-z.1⟩)
  intro p hp
  constructor
  · simpa [Quad.eval,sub_eq_add_neg] using hp.fst hk
  simp only [Quad.eval]
  unfold branch at hp
  linarith only [hp]

theorem branch.equal (h₁ : branch k z p) (h₂ : branch k w p) (hk : k ≠ 0)
    (he : z.1 = w.1) : z = w := by
  apply Prod.ext he
  have hw := h₂.fst hk
  unfold branch at h₁ h₂
  rw [he] at h₁
  exact sub_right_inj.mp (mul_left_cancel₀ hw (h₁.trans h₂.symm))

theorem branch.prod (h₁ : branch k z p) (h₂ : branch k z d) :
    (p.2-d.2)*((p.1-z.1)*(d.1-z.1)) = k*(d.1-p.1) := by
  unfold branch at *
  linear_combination (d.1-z.1)*h₁-(p.1-z.1)*h₂

theorem branch.two (hk : k ≠ 0) (I : Finset Pt) : TwoPerPair (branch k) I := by
  intro p d hpd J _ hh
  rcases J.eq_empty_or_nonempty with rfl|he
  · simp
  obtain ⟨z,hz⟩ := he
  obtain ⟨hp,hd⟩ := hh z hz
  have hne : p.2-d.2 ≠ 0 := by
    intro hn
    have h₁ := hp.prod hd
    rw [hn,zero_mul] at h₁
    have h₂ := (mul_eq_zero.mp h₁.symm).resolve_left hk
    exact hpd (Prod.ext (sub_eq_zero.mp h₂).symm (sub_eq_zero.mp hn))
  have hi : J.image Prod.fst ⊆ {z.1,p.1+d.1-z.1} := by
    apply image_subset_iff.mpr
    intro w hw
    obtain ⟨hu,hv⟩ := hh w hw
    have he' := mul_left_cancel₀ hne ((hu.prod hv).trans (hp.prod hd).symm)
    have hz' : (w.1-z.1)*(w.1-(p.1+d.1-z.1)) = 0 := by
      linarith only [he']
    simp only [mem_insert,mem_singleton]
    exact (mul_eq_zero.mp hz').imp sub_eq_zero.mp sub_eq_zero.mp
  have hin : Set.InjOn Prod.fst ↑J := fun x hx y hy =>
    (hh x hx).1.equal (hh y hy).1 hk
  rw [← card_image_of_injOn hin]
  exact (card_le_card hi).trans (by simpa using card_insert_le z.1 ({p.1+d.1-z.1} : Finset ℝ))

theorem hyper_grid (hk : k ≠ 0) (z : Pt)
    {s : ℕ} (hs : 8 ≤ s) (hL : 0 < L) (h : (S+T).card ≤ L*s)
    (hw : Hits (branch k z) S S (32*s)) :
    T.card*T.card*s ≤ (S+T).card*(S+T).card*((L*8)*(L*8))*2 := by
  let I := T ×ˢ T
  let R (w : Pt) := branch k (z.1+w.1,z.2+w.2)
  have hh (w) (hw' : w ∈ I) : Hits (R w) (S+T) (S+T) (32*s) := by
    obtain ⟨A,ha,hb,hc⟩ := hw
    obtain ⟨h₁,h₂⟩ := mem_product.mp hw'
    apply hits_of_injection (f:=fun p => (p.1+w.1,p.2+w.2)) hb
    · intro p hp
      obtain ⟨hp',hq⟩ := mem_product.mp (ha hp)
      exact mem_product.mpr ⟨add_mem_add hp' h₁,add_mem_add hq h₂⟩
    · intro p hp
      simpa only [R,branch,add_sub_add_right_eq_sub] using hc p hp
    exact fun _ _ _ _ e => Prod.ext (add_right_cancel (congrArg Prod.fst e))
      (add_right_cancel (congrArg Prod.snd e))
  have hd : TwoPerPair R I := by
    let f (w : Pt) : Pt := (z.1+w.1,z.2+w.2)
    intro p d hne J _ hg
    have hf : Function.Injective f := fun _ _ h =>
      Prod.ext (add_left_cancel (congrArg Prod.fst h)) (add_left_cancel (congrArg Prod.snd h))
    rw [← card_image_of_injective J hf]
    apply branch.two hk (J.image f) _ _ hne _ (Subset.refl _)
    intro w hw'
    obtain ⟨u,hu,heu⟩ := mem_image.mp hw'
    rw [← heu]
    exact hg _ hu
  have hu := pair_bound hL hs h h hh (fun _ _ => branch.ordered hk _) hd
  rwa [show I.card = T.card*T.card from card_product _ _] at hu

end Directions.SlopeSum
