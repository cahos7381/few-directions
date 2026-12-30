/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticCover

/-!
# A small power with almost no growth
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace Compression
open Filter

theorem eventual_exp (d : ℕ) : ∃ r : ℕ, 0<r ∧ (r:ℝ)^d < (257/256:ℝ)^(r-1) := by
  have hl := tendsto_pow_const_div_const_pow_of_one_lt d (r:=257/256) (by norm_num)
  obtain ⟨r,hr,he⟩ := ((eventually_gt_atTop 0).and
    (hl.eventually_lt_const (u:=256/257) (by norm_num))).exists
  refine ⟨r,hr,?_⟩
  have hh := (div_lt_iff₀ (by positivity : (0:ℝ)<(257/256)^r)).mp he
  convert hh using 1
  conv_rhs => rw [show r=r-1+1 by omega,pow_succ]
  ring

theorem slow {G : Type*} [CommMonoid G] [DecidableEq G] {U : Finset G} (hu : U.Nonempty)
    (hr : 0<r) (he : (r:ℝ)^d < (257/256:ℝ)^(r-1))
    (hg : ∀ n : ℕ, (U^(n+1)).card ≤ (n+1)^d * U.card) :
    ∃ j<r, 256*((U^(j+1))*U).card ≤ 257*(U^(j+1)).card := by
  by_contra! hc
  have lo (j : ℕ) (hj : j<r) : (257/256:ℝ)^j * U.card ≤ ((U^(j+1)).card:ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh : (257:ℝ)*((U^(j+1)).card:ℝ) < 256*(((U^(j+1))*U).card:ℝ) := by
        exact_mod_cast hc j (by omega)
      rw [pow_succ (257/256 : ℝ),pow_succ U (j+1)]
      linarith [ih (by omega)]
  have hh : ((U^(r-1+1)).card:ℝ) ≤ (r:ℝ)^d*U.card := by
    have hh := hg (r-1)
    rw [Nat.sub_add_cancel hr] at hh ⊢
    exact_mod_cast hh
  exact (not_lt.mpr ((lo (r-1) (by omega)).trans hh))
    (mul_lt_mul_of_pos_right he (by exact_mod_cast card_pos.mpr hu))

theorem full_products (hu : UnitSet P) (hm : (codes P).card≤3*P.card) :
    (P*P).card≤4*P.card := by
  have hs : P*P⊆products P ∪ P.image (fun z => z*z) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
    by_cases he : x=y
    · subst y
      exact mem_union_right _ (mem_image_of_mem _ hx)
    exact mem_union_left _ ((mem_products hu).mpr ⟨_,hx,_,hy,he,rfl⟩)
  have hi : (P.image (fun z => z*z)).card≤P.card := card_image_le
  have hh := (card_le_card hs).trans (card_union_le _ _)
  rw [prod_card] at hh
  omega

theorem quot_growth (hu : UnitSet P) (hn : P.Nonempty) (hm : (codes P).card≤3*P.card) :
    (P/P).card≤16*P.card ∧ ∀ n : ℕ, ((P/P)^(n+1)).card ≤ (n+1)^1024 * (P/P).card := by
  obtain ⟨U,rfl⟩ := exists_lift hu
  have hnu : U.Nonempty := card_pos.mp (by rw [←card_coords];exact card_pos.mpr hn)
  have hm' : coords (U*U) = coords U * coords U := image_mul (Units.coeHom ℂ)
  have hq : coords (U/U) = coords U / coords U := image_div (Units.coeHom ℂ)
  have hb := full_products hu hm
  rw [←hm',card_coords,card_coords] at hb
  rw [←hq,card_coords,card_coords]
  constructor
  · simpa using pluennecke hnu hb 1 1
  intro n
  have hp : coords ((U/U)^(n+1)) = (coords (U/U))^(n+1) := image_pow (Units.coeHom ℂ) _ _
  rw [←hp,card_coords]
  exact growth hnu hb n

theorem quot_identity (hu : UnitSet P) (hn : P.Nonempty) : 1 ∈ P/P := by
  obtain ⟨x,hx⟩ := hn
  exact mem_div.mpr ⟨_,hx,_,hx,div_self (unit_ne (hu _ hx))⟩

theorem quot_roots (hu : UnitSet P) (ht : 0<t) (ho : InOrbit P t) : P/P⊆roots t := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hz
  rw [mem_roots ht,div_pow,ho _ hx _ hy,div_self (pow_ne_zero _ (unit_ne (hu _ hy)))]

theorem pow_roots (ht : 0<t) (hs : Q⊆roots t) (n : ℕ) : Q^n⊆roots t := by
  induction n with
  | zero => simp [mem_roots ht]
  | succ n ih =>
    rw [pow_succ]
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
    rw [mem_roots ht,mul_pow,(mem_roots ht).mp (ih hx),(mem_roots ht).mp (hs hy),one_mul]

set_option exponentiation.threshold 1024 in
theorem slow_power : ∃ C : ℕ, 1≤C ∧ ∀ P : Finset ℂ, UnitSet P → P.Nonempty →
    (codes P).card≤3*P.card → ∃ j : ℕ, ((P/P)^(j+1)).card ≤ C*P.card ∧
      256*(((P/P)^(j+1))*(P/P)).card ≤ 257*((P/P)^(j+1)).card := by
  obtain ⟨r,hr,he⟩ := eventual_exp 1024
  refine ⟨r^1024*16,by change 0<_;positivity,?_⟩
  intro P hu hn hm
  obtain ⟨hq,hg⟩ := quot_growth hu hn hm
  obtain ⟨j,hj,hs⟩ := slow ⟨1,quot_identity hu hn⟩ hr he hg
  exact ⟨j,(hg j).trans (by rw [mul_assoc];exact Nat.mul_le_mul (Nat.pow_le_pow_left hj _) hq),hs⟩

end Compression

end Directions.BandGap.Lift.Drop.Gram.Window
