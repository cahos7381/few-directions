/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleMaximal

/-!
# Projecting an entire column in a common unit
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {E : Finset (ℂ × ℂ)} {A₀ r Λ : ℝ} {W : ℕ → ℝ}

def row (P : Finset ℂ) (t : ℕ) (x : ℂ) := level (tilt P t) x

def select (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (t : ℕ) :=
  E.filter fun e => label P e = t

def Gap (P : Finset ℂ) (W : ℕ → ℝ) (M : ℕ) (e : ℂ × ℂ) :=
  0 < W (label P e) ∧ (P.filter fun z =>
    |level (tilt P (label P e)) (z-e.1)| ≤ W (label P e)*reach e.1 e.2).card ≤ M

def Drift (P : Finset ℂ) (A Λ : ℝ) (W : ℕ → ℝ) (e : ℂ × ℂ) :=
  ∃ u ∈ P, e.1 ≠ u ∧ reach e.1 u ≤ reach e.1 e.2 ∧
    |tilt P (label P e) - tilt P (tick P e.1 u)| *reach e.1 u ≤
      A*W (label P e)*reach e.1 e.2 ∧
    Λ*reach e.1 e.2 ≤ length P (e.1,u) e.2*reach e.1 u

def steps (P : Finset ℂ) (L M : ℕ) (A Λ : ℝ) (W : ℕ → ℝ) :=
  P.offDiag.filter fun e => TwoSided P A L e ∧ Gap P W M e ∧ Drift P A Λ W e

theorem row_sub (P : Finset ℂ) (t : ℕ) (x y : ℂ) :
    row P t y-row P t x = level (tilt P t) (y-x) := by
  simp only [row,level,Complex.sub_im,Complex.sub_re]
  ring

theorem Gap.bound (h : Gap P W M e) (he : label P e = t) (hr : r ≤ reach e.1 e.2) :
    (aisle P (row P t) (row P t e.1) (W t*r)).card ≤ M := by
  subst t
  apply le_trans _ h.2
  apply card_le_card
  intro p hp
  obtain ⟨hp,hh⟩ := mem_filter.mp hp
  rw [row_sub] at hh
  exact mem_filter.mpr ⟨hp,hh.trans (mul_le_mul_of_nonneg_left hr h.1.le)⟩

theorem row_label (hc : Rank.Projection.Clean P)
    (he : e ∈ P.offDiag) (ht : label P e = t) :
    row P t e.2 = row P t e.1 := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp he
  have ht' : Wiring.Edge P t e.1 e.2 := ⟨hx,hy,hne,ht⟩
  apply sub_eq_zero.mp
  rw [row_sub,ht'.tilt_eq]
  apply abs_eq_zero.mp
  rw [abs_level_eq (hc.re_ne hx hy hne),sub_self,abs_zero,zero_mul]

theorem row_bound (hc : Rank.Projection.Clean P)
    (he : E ⊆ P.offDiag) (ht : ∀ e ∈ E, label P e = t) (hg : ∀ e ∈ E, Gap P W M e)
    (hr : 0 < r) (hp : Packed E A₀ r) (hx : e ∈ E) :
    (aisle E (fun a => row P t a.1) (row P t e.1) (W t*r)).card ≤ M*M := by
  apply le_trans _ (Nat.mul_le_mul_left _ ((hg _ hx).bound (ht _ hx) (hp _ hx).1))
  apply card_le_mul_card_image_of_maps_to (f:=Prod.fst)
  · intro a ha
    obtain ⟨ha,hh⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_offDiag.mp (he ha)).1,hh⟩
  intro z hz
  let U := (aisle E (fun a => row P t a.1) (row P t e.1) (W t*r)).filter fun a => a.1 = z
  change U.card ≤ M
  rcases U.eq_empty_or_nonempty with hu|⟨a,ha⟩
  · simp [hu]
  obtain ⟨ha,hz'⟩ := mem_filter.mp ha
  have ha' := (mem_filter.mp ha).1
  apply le_trans _ ((hg _ ha').bound (ht _ ha') (hp _ ha').1)
  apply card_le_card_of_injOn Prod.snd
  · intro b hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    have hb'' := (mem_filter.mp hb).1
    refine mem_filter.mpr ⟨(mem_offDiag.mp (he hb'')).2.1,?_⟩
    rw [row_label hc (he hb'') (ht _ hb''),hz',hb',sub_self,abs_zero]
    have hw := (hg _ ha').1
    rw [ht _ ha'] at hw
    positivity
  exact fun _ h₁ _ h₂ he => Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) he

theorem row_train (hc : Rank.Projection.Clean P) (he : E ⊆ P.offDiag)
    (hx : x ∈ P) (hy : y ∈ P) (hu : u ∈ P)
    (hxy : x ≠ y) (hxu : x ≠ u)
    (hr : ∀ a ∈ E, reach a.1 a.2 ≤ r) (ht : tick P x y = t) :
    (train P E x y u).card ≤ (aisle P (row P t) (row P t x)
      (|tilt P t-tilt P (tick P x u)| *r)).card := by
  subst t
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨p,z⟩ ha
    obtain ⟨ha,hj⟩ := mem_filter.mp ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    change p = x at hp
    subst p
    obtain ⟨_,hz,hxz⟩ := mem_offDiag.mp (he ha)
    have h₁ : Wiring.Edge P (tick P x z) x z := ⟨hx,hz,hxz,rfl⟩
    have h₂ : Wiring.Edge P (tick P x u) x u := ⟨hx,hu,hxu,rfl⟩
    have h₃ : Wiring.Edge P (tick P x y) x y := ⟨hx,hy,hxy,rfl⟩
    refine mem_filter.mpr ⟨hz,?_⟩
    rw [row_sub,abs_level_eq (hc.re_ne hx hz hxz),←h₁.tilt_eq,abs_sub_comm
      (tilt P (tick P x y)) (tilt P (tick P x u))]
    exact mul_le_mul (corridor_slope h₃.bound h₂.bound hj) (hr _ ha)
      (abs_nonneg _) (abs_nonneg _)
  intro a ha b hb hh
  exact Prod.ext ((mem_filter.mp (mem_filter.mp ha).1).2.trans
    (mem_filter.mp (mem_filter.mp hb).1).2.symm) hh

end Directions.BandGap.Lift.Angles
