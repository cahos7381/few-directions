/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowDense

/-!
# Quotienting by the ratio of two extreme phases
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


def pack (x : ℂ) : ℂˣ := if hx : x≠0 then Units.mk0 x hx else 1
abbrev Cylinder (g : ℂ) := ℂˣ ⧸ Subgroup.zpowers (pack g)
def proj (g x : ℂ) : Cylinder g := (QuotientGroup.mk' (Subgroup.zpowers (pack g))) (pack x)

theorem val_pack (hx : x≠0) : (pack x : ℂ)=x := by simp [pack,hx]

theorem proj_mul (hx : x≠0) (hy : y≠0) : proj g (x*y)=proj g x*proj g y := by
  have he : pack (x*y)=pack x*pack y := Units.ext (by
    rw [Units.val_mul,val_pack hx,val_pack hy,val_pack (mul_ne_zero hx hy)])
  unfold proj
  rw [he,map_mul]

theorem proj_div (hx : x≠0) (hy : y≠0) : proj g (x/y)=proj g x/proj g y := by
  have he : pack (x/y)=pack x/pack y := Units.ext (by
    rw [Units.val_div_eq_div_val,val_pack hx,val_pack hy,val_pack (div_ne_zero hx hy)])
  unfold proj
  rw [he,map_div]

theorem proj_one (g : ℂ) : proj g 1=1 := by
  have he : pack 1=1 := Units.ext (val_pack one_ne_zero)
  unfold proj
  rw [he,map_one]

theorem proj_eq (hg : g≠0) (hx : x≠0) (hy : y≠0) :
    proj g x=proj g y ↔ ∃ k : ℤ, x/y=g^k := by
  change (↑(pack x) : Cylinder g) = ↑(pack y) ↔ _
  rw [QuotientGroup.eq_iff_div_mem,Subgroup.mem_zpowers_iff]
  apply exists_congr
  intro k
  rw [←Units.val_inj,Units.val_div_eq_div_val,Units.val_zpow_eq_zpow_val,val_pack hg,val_pack hx,val_pack hy]
  exact eq_comm

theorem proj_self (g : ℂ) (hg : g≠0) : proj g g = 1 := by
  rw [←proj_one g]
  exact (proj_eq hg hg one_ne_zero).mpr ⟨1,by rw [div_one,zpow_one]⟩

theorem proj_zpow (hx : x≠0) (k : ℤ) : proj g (x^k) = (proj g x)^k := by
  have he : pack (x^k)=(pack x)^k := Units.ext (by
    rw [Units.val_zpow_eq_zpow_val,val_pack hx,val_pack (zpow_ne_zero _ hx)])
  unfold proj
  rw [he,map_zpow]

theorem proj_sq (hx : x≠0) : proj g (x^2) = (proj g x)^2 := by
  rw [pow_two,pow_two,proj_mul hx hx]

theorem proj_onto (v : Cylinder g) : ∃ x : ℂ, x≠0 ∧ proj g x=v := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ v
  refine ⟨x,x.ne_zero,?_⟩
  unfold proj
  rw [show pack (x:ℂ)=x from Units.ext (val_pack x.ne_zero)]

theorem proj_neg (hx : x≠0) : proj g (-x) = proj g (-1)*proj g x := by
  rw [←proj_mul (neg_ne_zero.mpr one_ne_zero) hx,neg_one_mul]

theorem square_cases (hg : g≠0) (hc : c^2=g) {v : Cylinder g} (hv : v^2=1) :
    v=1 ∨ v=proj g c ∨ v=proj g (-1) ∨ v=proj g (-1)*proj g c := by
  obtain ⟨x,hx,rfl⟩ := proj_onto v
  rw [←proj_sq hx,←proj_one g,proj_eq hg (pow_ne_zero _ hx) one_ne_zero] at hv
  obtain ⟨k,hk⟩ := hv
  rw [div_one,←hc,←zpow_ofNat c 2,←zpow_mul,mul_comm,zpow_mul,zpow_ofNat] at hk
  have hne : c ≠ 0 := by
    rintro rfl
    simp at hc
    exact hg hc.symm
  have hp : proj g (c^k)=1 ∨ proj g (c^k)=proj g c := by
    have he : proj g c ^ 2 = 1 := by rw [←proj_sq hne,hc,proj_self _ hg]
    rw [proj_zpow hne]
    rcases Int.even_or_odd k with ⟨i,rfl⟩|⟨i,rfl⟩
    · left
      rw [←two_mul,zpow_mul (proj g c) 2 i,zpow_ofNat (proj g c) 2,he,one_zpow (α:=Cylinder g)]
    right
    rw [zpow_add,zpow_mul (proj g c) 2 i,zpow_ofNat (proj g c) 2,he,one_zpow (α:=Cylinder g),one_mul ((proj g c) ^ (1:ℤ)),zpow_one (proj g c)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hk with rfl|rfl
  · exact hp.imp_right Or.inl
  rw [proj_neg (zpow_ne_zero _ hne)]
  exact .inr (.inr (hp.imp (fun h => by rw [h,mul_one (proj g (-1))]) (fun h => by rw [h])))

theorem square_bound (hg : g≠0) (U : Finset (Cylinder g)) (p : Cylinder g) :
    (U.filter (fun y => y*y=p)).card ≤ 4 := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq g (by decide : 0<2)
  by_cases hs : (U.filter (fun y => y*y=p)).Nonempty
  · obtain ⟨z,hz⟩ := hs
    let T := ({1,proj g c,proj g (-1),proj g (-1)*proj g c} : Finset (Cylinder g))
    have ht : T.card≤4 := by
      unfold T
      exact (card_insert_le ..).trans (Nat.succ_le_succ
        ((card_insert_le ..).trans (Nat.succ_le_succ card_le_two)))
    have hi : U.filter (fun y => y*y=p) ⊆ T.image (·*z) := by
      intro y hy
      have he : (y/z)^2 = 1 := by
        rw [div_pow y z 2,pow_two,pow_two,(mem_filter.mp hy).2,(mem_filter.mp hz).2,div_eq_mul_inv p p,mul_inv_cancel p]
      refine mem_image.mpr ⟨y/z,?_,div_mul_cancel ..⟩
      simp only [T,mem_insert,mem_singleton]
      exact square_cases hg hc he
    exact (card_le_card hi).trans (card_image_le.trans ht)
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
  omega

end Directions.BandGap.Lift.Drop.Gram.Window
