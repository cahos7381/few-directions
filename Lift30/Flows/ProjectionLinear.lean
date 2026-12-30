/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowMass

/-!
# Rescaling a potential counterexample into the unit disk
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

open Wiring Wiring.Sectors
open Function

open Turn28

theorem shrink (P : Finset ℂ) : ∃ F : PlaneMap, ∀ y ∈ P.image F, ‖y‖ ≤ 1 := by
  obtain ⟨R,hR⟩ := (P.finite_toSet.image (fun z => ‖z‖)).bddAbove
  let M := |R|+1
  have hm : 0 < M := by unfold M;positivity
  refine ⟨multiplyBy (M:ℂ)⁻¹ (by exact inv_ne_zero (by exact_mod_cast hm.ne')),?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have hx' : ‖x‖ ≤ R := hR (Set.mem_image_of_mem _ hx)
  rw [multiplyBy_apply,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hm,inv_mul_le_iff₀ hm,mul_one]
  exact hx'.trans ((le_abs_self R).trans (by unfold M;linarith))

open SpanCount

theorem pull {P : Finset ℂ} (F : PlaneMap) (h : Concentrated (P.image F)) :
    Concentrated P := by
  obtain ⟨X,hX,hg,hq,hn⟩ := h
  refine ⟨X.image F.symm,?_,hg.image_affine F.symm,hq.image_affine F.symm,?_⟩
  · have hh := image_mono F.symm hX
    rwa [image_affine_symm] at hh
  rwa [card_image_of_injective _ F.symm.injective,← card_image_of_injective P F.injective]

theorem normalize {P : Finset ℂ} {B : ℕ} (hb : LineBound P B) (hc : ¬Concentrated P) :
    ∃ S : Finset ℂ, S.card = P.card ∧ (lines S).card = (lines P).card ∧
      ¬Concentrated S ∧ Clean S ∧ LineBound S B ∧ Wide S ∧ ∀ y ∈ S, ‖y‖ ≤ 1 := by
  obtain ⟨F,hF⟩ := shrink P
  obtain ⟨u,hu,hr,hw⟩ := rotate_once (P.image F)
  refine ⟨_,(Turn28.card hu _).trans (card_image_of_injective _ F.injective),
    (lines_card hu _).trans (card_lines_affine F P),?_,hr,
    (hb.image_affine F).image_affine (multiplyBy u (ne_zero hu)),hw,Turn28.bounded hu hF⟩
  intro h
  exact hc (pull F (pull (multiplyBy u (ne_zero hu)) h))

theorem linear_boards {D B : ℕ} (hd : 2 ≤ D)
    (he : ∀ N : ℕ, ∃ P : Finset ℂ, LineBound P B ∧ N ≤ P.card ∧
      (lines P).card ≤ D*P.card ∧ ¬Concentrated P) :
    ∃ S : ℕ → Finset ℂ, Boards S ((B+1:ℕ) : ℝ) := by
  choose P hg hn hm hc using fun n : ℕ => he (n+2)
  choose S hs hl hf hr hx hw hb using fun i => normalize (hg i) (hc i)
  have ht (i : ℕ) : i+2 ≤ (S i).card := (hn i).trans_eq (hs i).symm
  have hu : Tendsto (fun n => (S n).card) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_add_right i 2).trans (ht i)) tendsto_id
  refine ⟨S,fun n => by have := ht n;omega,hr,?_,hw,?_,hu,?_⟩
  · intro n
    rw [Nat.floor_natCast]
    exact (hx n).weaken (Nat.le_succ _)
  · intro n y hy
    exact (hb _ y hy).trans (by simp)
  obtain ⟨L,C,N,hC,h⟩ := SpanCount.supply B D hd
  refine ⟨L,C,hC,?_⟩
  filter_upwards [hu.eventually (eventually_ge_atTop N)] with n hn
  apply h _ (hr n) (hx n) (hw n) hn _ (hf n)
  rw [hl,hs]
  exact hm n

end Directions.BandGap.Lift.Rank.Projection
