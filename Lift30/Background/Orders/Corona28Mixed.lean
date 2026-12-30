module

public import Lift30.Background.Orders.Corona28Ruler

/-!
# Detecting a single coset by a small mixed product

Kneser's theorem is used once, on a large fibre A and a well chosen
second fibre B. If |AB|−|B| < |A|/2 then A is in one finite orbit of
order at most |AB|.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {A B S T : Finset ℂ} {h k : ℕ} {x y a b : ℂ}

/-- Membership in a single coset of the h-th roots of unity. -/
def InOrbit (A : Finset ℂ) (h : ℕ) :=
  ∀ a∈A, ∀ b∈A, a^h=b^h

theorem InOrbit.card (ho : InOrbit A h) (hh : 0<h) (hu : UnitSet A) :
    A.card ≤ h := by
  by_cases hn : A.Nonempty
  · obtain ⟨a,ha⟩ := hn
    have hs : A ⊆ lift h {a^h} := fun b hb =>
      (mem_lift hh).mpr (mem_singleton.mpr (ho _ hb _ ha))
    have hu' : UnitSet {a^h} := by
      intro z hz
      rw [mem_singleton.mp hz,norm_pow,hu _ ha,one_pow]
    have hc := card_le_card hs
    rwa [card_lift hh hu',card_singleton,one_mul] at hc
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem InOrbit.mul (ha : InOrbit A h) (hb : InOrbit B h) :
    InOrbit (A*B) h := by
  intro x hx y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hx
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_mul.mp hy
  rw [mul_pow,mul_pow,ha _ hu _ hp,hb _ hv _ hq]

theorem unit_mul (hu : UnitSet A) (hv : UnitSet B) : UnitSet (A*B) := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
  rw [norm_mul,hu _ ha,hv _ hb,one_mul]

theorem shift_card (a : ℂ) (ha : a≠0) (A : Finset ℂ) :
    (A.image (·*a)).card=A.card :=
  card_image_of_injective _ (fun _ _ he => mul_right_cancel₀ ha he)

theorem right_size (hu : UnitSet B) (hb : B.Nonempty) (A : Finset ℂ) :
    A.card ≤ (A*B).card := by
  obtain ⟨b,hb⟩ := hb
  have hs : A.image (·*b) ⊆ A*B := image_subset_iff.mpr fun _ hx => mul_mem_mul hx hb
  exact (shift_card b (unit_ne (hu _ hb)) _).ge.trans (card_le_card hs)

theorem left_size (hu : UnitSet A) (ha : A.Nonempty) (B : Finset ℂ) :
    B.card ≤ (A*B).card := by
  rw [mul_comm]
  exact right_size hu ha B

theorem InOrbit.spread (ho : InOrbit A h) (ha : UnitSet A) (hu : UnitSet B)
    (hc : (A*B).card < 2*A.card) : InOrbit B h := by
  intro b hb c hcs
  by_contra he
  have hd : Disjoint (A.image (·*b)) (A.image (·*c)) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,hy'⟩ := mem_image.mp hz'
    have hz := unit_ne (ha _ hy)
    have hp := congrArg (·^h) hy'
    rw [mul_pow,mul_pow,ho _ hx _ hy] at hp
    exact he (mul_left_cancel₀ (pow_ne_zero _ hz) hp.symm)
  have hs : A.image (·*b) ∪ A.image (·*c) ⊆ A*B :=
    union_subset (image_subset_iff.mpr fun _ hx => mul_mem_mul hx hb)
      (image_subset_iff.mpr fun _ hx => mul_mem_mul hx hcs)
  have h := card_le_card hs
  rw [card_union_of_disjoint hd,shift_card _ (unit_ne (hu _ hb)),
    shift_card _ (unit_ne (hu _ hcs))] at h
  omega

theorem mixed_units {X Y : Finset ℂˣ} (hx : X.Nonempty) (hy : Y.Nonempty)
    (hm : 2*(X*Y).card < 2*Y.card+X.card) :
    ∃ h:ℕ, X.card ≤ h ∧ h ≤ (X*Y).card ∧ InOrbit (coords X) h := by
  let H := (X*Y).mulStabilizer
  have hg : IsFiniteSubgroup H := period_group (hx.mul hy)
  have h₁ : X.card ≤ (X*H).card := card_le_card (subset_mul_left _ hg.one_mem)
  have h₂ : Y.card ≤ (Y*H).card := card_le_card (subset_mul_left _ hg.one_mem)
  have hk : (X*H).card + (Y*H).card ≤ (X*Y).card + H.card :=
    card_mul_stabilizer_add_le hx hy
  have hc : (phases H.card X).card ≤ 1 := by
    by_contra! hn
    have hp := Nat.mul_le_mul_right H.card hn
    rw [←phases_card hg] at hp
    omega
  have hw : (X*H).card ≤ H.card := by
    rw [phases_card hg]
    simpa using Nat.mul_le_mul_right H.card hc
  have hh : H.card ≤ (X*Y).card := by
    have hh := card_le_card_mul_left (t:=H) (hx.mul hy)
    rwa [show X*Y*H = X*Y from mul_mulStabilizer_eq_self (hx.mul hy)] at hh
  refine ⟨H.card,h₁.trans hw,hh,?_⟩
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact card_le_one.mp hc _ (mem_image_of_mem (power H.card) ha) _
    (mem_image_of_mem (power H.card) hb)

theorem mixed (hu : UnitSet A) (hv : UnitSet B) (ha : A.Nonempty) (hb : B.Nonempty)
    (hm : 2*(A*B).card < 2*B.card+A.card) :
    ∃ h:ℕ, A.card ≤ h ∧ h ≤ (A*B).card ∧ InOrbit A h := by
  obtain ⟨X,rfl⟩ := exists_lift hu
  obtain ⟨Y,rfl⟩ := exists_lift hv
  have hx : X.Nonempty := card_pos.mp (by rw [←card_coords]; exact card_pos.mpr ha)
  have hy : Y.Nonempty := card_pos.mp (by rw [←card_coords]; exact card_pos.mpr hb)
  have hc : coords X * coords Y = coords (X*Y) := (image_mul (Units.coeHom ℂ)).symm
  rw [hc,card_coords,card_coords,card_coords] at hm
  rw [hc,card_coords,card_coords]
  exact mixed_units hx hy hm

end Directions.Corona
