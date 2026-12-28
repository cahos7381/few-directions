module

public import Directions.NearMinimum.SpreadObservation
public import Directions.NearMinimum.Linear
public import Directions.Occupancy.LookHalf

/-!
# From a dense conic subrelation to the sharp inverse conclusion
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}
    {d₁ : ℕ → Tri} {h : ℕ} {f : Form} {wgt : ℂ → ℕ}
    {g : ℕ}
    {F₀ : PlaneMap} {Z : Finset (Submodule ℝ ℂ)}

theorem principal_size (hg : 0<g) (hc : 2≤c) (hn : 10^27*g^11*c^5 ≤ n)
    (hv : n ≤ 2048*g^3*r) : 7*10^29*((c+1)/2)^9*n^5 ≤ r^7 := by
  have h₁ : 7*10^29*((c+1)/2)^9*(2048*g^3)^7 ≤ n^2 := by
    calc
      _ = (7*10^29*2048^7)*g^21*((c+1)/2)^9 := by ring
      _ ≤ 10^54*g^22*c^10 := Nat.mul_le_mul (Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_right hg (by decide)))
        ((Nat.pow_le_pow_left (show (c+1)/2≤c by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by decide)))
      _ = (10^27*g^11*c^5)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hn _
  apply Nat.le_of_mul_le_mul_left _ (show 0<(2048*g^3)^7 by positivity)
  linarith only [Nat.mul_le_mul_right (n^5) h₁,Nat.pow_le_pow_left hv 7]

theorem principal (hp : General P) (hg : 0<g) (hc : 2 ≤ c) (hn : 10^27*g^11*c^5 ≤ P.card)
    (hn' : 9000000*c^7 ≤ P.card) (hm : (lines P).card ≤ c*P.card)
    (hx : X ⊆ P) (he : OnConic X) (ho : P.card < 1024*g^3*X.card) :
    ∃ U ⊆ P, OnConic U ∧ P.card ≤ U.card+2*(c-1) ∧
      ∀ B ⊆ P, OnConic B → 2*c+2 < B.card → B ⊆ U := by
  have ha : 5 ≤ X.card := by
    by_contra! h
    have ht : g^3 ≤ g^11*c^5 := (Nat.pow_le_pow_right hg (by decide : 3 ≤ 11)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
    linarith only [Nat.mul_le_mul ht (show X.card ≤ 4 by omega),ho,hn,Nat.zero_le (g^11*c^5)]
  obtain ⟨V,hv,hl,hu⟩ := half_conic (hp.mono hx) ha he
  exact linear_conic hc hp (hv.trans hx) hu hn' hm (principal_size hg hc hn
    (by linarith only [ho,Nat.mul_le_mul_left (g^3) hl]))

theorem Family.inverse (a : Family P I d₁) (hp : General P) (hg : 0<g) (hc : 2 ≤ c)
    (hn : 10^27*g^11*c^5 ≤ P.card) (hn' : 9000000*c^7 ≤ P.card)
    (hm : (lines P).card ≤ c*P.card) (hr : I.card ≤ P.card)
    (he : ∀ i ∈ I, V i ⊆ P) (hu : Legal I d₁ V)
    (hv : I.card*P.card ≤ g*mass I V) (hh : 0<h) (hs : Stabbing I d₁ P h)
    (hl : Long I.card P.card (c*P.card) (g^2*h)) :
    ∃ U ⊆ P, OnConic U ∧ P.card ≤ U.card+2*(c-1) ∧
      ∀ B ⊆ P, OnConic B → 2*c+2 < B.card → B ⊆ U := by
  have ht : Uses I d₁ V (lines P) := by
    intro i hi p h x hx
    exact mem_image.mpr ⟨(x,p),mem_offDiag.mpr ⟨Tri.mem (a.valid _ hi) hx,he _ hi h,
      fun e => hu _ hi _ h (by change x=p at e;exact e ▸ hx)⟩,rfl⟩
  have h₁ : 10^10*g^2 ≤ P.card :=
    ((Nat.mul_le_mul (by decide : 10^10 ≤ 10^27) (Nat.pow_le_pow_right hg (by decide : 2 ≤ 11))).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 5))).trans hn
  obtain ⟨X,hx,hq,hd⟩ := a.capture hp (Subset.refl _) hg h₁ hr (Nat.le_mul_of_pos_left _ (by omega))
    hm he hu ht hv hh hs hl
  refine principal hp hg hc hn hn' hm hx hq ?_
  have ha : onTrace I d₁ V X ≤ I.card*X.card :=
    (sum_le_card_nsmul _ _ _ (fun _ _ => card_le_card inter_subset_right)).trans
      (Nat.mul_le_mul_right _ (card_filter_le ..))
  by_contra! h
  linarith only [hd,Nat.mul_le_mul_left (1024*g^3) ha,Nat.mul_le_mul_left I.card h]

end Spread

end Views

end Directions
