/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatTests

/-!
# A common price per unit of strip occupancy
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver.Selection

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z U₀ V₀ : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles Shelves
variable {α β : Type*} {z : ℂ} {r₀ w₀ : ℝ} {p₀ : ℂ → ℝ}

variable {β₀ : ℤ} {ε Λ : ℝ} {ω : ℕ → ℝ}

def tariff (D K q c k : ℕ) :=
  limitRatio 16 (Geometry.spacingPrice D K (4*q)) * ((c*k:ℕ):ℝ)

def coefficient (D K q c : ℕ) := max 1 (tariff D K q c 1)

theorem coefficient_one (D K q c : ℕ) : 1 ≤ coefficient D K q c := le_max_left ..

theorem tariff_le (D K q c k : ℕ) : tariff D K q c k ≤ coefficient D K q c*k := by
  have hh : tariff D K q c 1 ≤ coefficient D K q c := le_max_right ..
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
  unfold tariff
  rw [Nat.mul_one,Nat.cast_mul,mul_assoc]

theorem four_classes {p : ℂ × ℂ → Bool × Bool → Prop}
    (hh : ∀ e ∈ E, ∃ z, p e z) :
    ∃ z, ∃ G ⊆ E, E.card ≤ 4*G.card ∧ ∀ e ∈ G, p e z := by
  choose! f hf using hh
  obtain ⟨z,_,hz⟩ := peak (A:=E) (V:=Finset.univ) univ_nonempty f (fun _ _ => mem_univ _)
  have hn : (Finset.univ : Finset (Bool × Bool)).card=4 := by decide
  rw [hn] at hz
  refine ⟨z,_,filter_subset _ _,hz,?_⟩
  intro e he
  obtain ⟨he',heq⟩ := mem_filter.mp he
  rw [←heq]
  exact hf _ he'

namespace Geometry

variable (h : Geometry P F K)

theorem faults (hh : h.Refit C W G) (hr : R ≤ W) (ha : 0 < A)
    (hc : 0 < c) (hk : 0 < k) (hl : (lines P).card ≤ D*P.card) (q b : ℕ) :
    q*(G.filter (Fault P (lhs F) R A c k b (tariff D K q c k))).card ≤ P.card^2 := by
  let E := G.filter (Fault P (lhs F) R A c k b (tariff D K q c k))
  let test (e : ℂ × ℂ) (z : Bool × Bool) :=
      OneSide.Gap P (widthOf P (A*k) z.1) (c*k) (signOf z.2) e ∧
      Limited P W (tariff D K q c k) (widthOf P (A*k) z.1) e
  have he (e) (he : e ∈ E) : ∃ z, test e z :=
    fault_test (h.narrow.short _ (hh.sub (mem_filter.mp he).1)).1 h.narrow.inputs
      hr ha hk (mem_filter.mp he).2
  obtain ⟨z,U,hu,hU,hu'⟩ := four_classes he
  apply (Nat.mul_le_mul_left _ hU).trans
  rw [←mul_assoc,mul_comm q]
  exact h.sparse_spacing hh (hu.trans (filter_subset _ _)) (Nat.mul_pos hc hk)
    (sign_abs z.2) (fun _ h' => (hu' _ h').1) (fun _ h' => (hu' _ h').2) hl

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
