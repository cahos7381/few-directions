/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichProducts

/-!
# Only a bounded number of scales can have uniformly small sumsets
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Motion

variable {T : Finset ℝ}

def move (r : ℝ) (x : ℂ) : Motion :=
  if hr : r ≠ 0 then ⟨r,x,hr⟩ else shift x

@[simp] theorem move_scale {r : ℝ} (hr : r ≠ 0) (x : ℂ) :
    (move r x).scale = r := by simp [move,hr]

@[simp] theorem move_offset (r : ℝ) (x : ℂ) : (move r x).offset = x := by
  by_cases hr : r = 0 <;> simp [move,hr]

def scaleSum (P : Finset ℂ) (r : ℝ) := P + P.image fun x => r • x

def carriers (P : Finset ℂ) (T : Finset ℝ) : Finset Motion :=
  T.biUnion fun r => (scaleSum P r).image (move (-r))

theorem carriers_upper (hc : ∀ r ∈ T, (scaleSum P r).card ≤ C*P.card) :
    (carriers P T).card ≤ T.card*(C*P.card) := by
  apply card_biUnion_le.trans
  rw [←smul_eq_mul,←sum_const]
  exact sum_le_sum (fun r hr => card_image_le.trans (hc r hr))

theorem carriers_lower (ht : ∀ r ∈ T, r ≠ 0) (P : Finset ℂ) :
    T.card*P.card^2 ≤ (visits P (carriers P T)).card := by
  rw [sq,←card_product,←card_product]
  let f := fun v : ℝ × ℂ × ℂ => (move (-v.1) (v.2.1 + v.1 • v.2.2),v.2.2)
  apply card_le_card_of_injOn f
  · rintro ⟨r,x,y⟩ hv
    obtain ⟨hr,hv⟩ := mem_product.mp hv
    obtain ⟨hx,hy⟩ := mem_product.mp hv
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_biUnion.mpr ⟨r,hr,mem_image_of_mem _
      (add_mem_add hx (mem_image_of_mem _ hy))⟩,hy⟩,?_⟩
    dsimp only [f,act]
    rw [move_scale (neg_ne_zero.mpr (ht r hr)),move_offset,neg_smul]
    convert hx using 1
    abel
  rintro ⟨r,x,y⟩ hv ⟨s,u,v⟩ hw he
  obtain ⟨hg,rfl⟩ := Prod.mk.inj he
  have hh := congrArg scale hg
  change (move (-r) (x+r • y)).scale=(move (-s) (u+s • y)).scale at hh
  rw [move_scale (neg_ne_zero.mpr (ht r (mem_product.mp hv).1)),
      move_scale (neg_ne_zero.mpr (ht s (mem_product.mp hw).1)),neg_inj] at hh
  subst s
  have hk := congrArg offset hg
  simp only [move_offset,add_left_inj] at hk
  exact Prod.ext rfl (Prod.ext hk rfl)

theorem scales_small (ht : ∀ r ∈ T, r ≠ 0) (hp : 0 < C) (hn : 6*C ≤ P.card)
    (hc : ∀ r ∈ T, (scaleSum P r).card ≤ C*P.card) :
    T.card ≤ 290*C^3 := by
  have hl := carriers_lower ht P
  have hu := carriers_upper hc
  have hv := rich_card (P := P) (G := carriers P T) hp hn
    (by linarith only [Nat.mul_le_mul_left C hl,Nat.mul_le_mul_left P.card hu])
  have hw : 0 < P.card := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < P.card^2 by positivity)
  exact hl.trans ((card_filter_le ..).trans (by
    rw [card_product]
    exact (Nat.mul_le_mul_right _ hv).trans_eq (by ring)))

end Directions.BandGap.Lift.Rich
