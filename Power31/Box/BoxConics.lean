/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Box.BoxLevels

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Box

open Matrix MvPolynomial

/-! A quadratic meets a generic projection in at most twice the side length. -/

variable {d q : ℕ} {u : Param d} {S A : Finset (Point d q)}

theorem fails_extension {T : Finset ℂ} (hg : General T) (hn : 6 ≤ T.card) :
    ∃ w : ℂ, ¬OnConic (insert w T) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1<T.card by omega)
  let w := x+(x-y)
  have hxw : x ≠ w := by
    intro hh
    have hh' := add_left_cancel (show x+0 = x+(x-y) by rw [add_zero]; exact hh)
    exact hxy (sub_eq_zero.mp hh'.symm)
  have hyw : y ≠ w := by
    intro hh
    have ht : 2*(x-y) = 0 := by unfold w at hh; linear_combination -hh
    exact hxy (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (by norm_num)))
  have hc : Collinear ℝ ({x,y,w} : Set ℂ) := by
    rw [collinear_iff_turn hxy hxw]
    simp [w,turn,Directions.det]
    ring
  have h₀ : w ∉ T := fun h => hg _ hx _ hy _ h hxy hxw hyw hc
  refine ⟨w,fun he => ?_⟩
  have h' := ((LineBound.of_general hg).insert_point w).general_of_conic he
    (by rw [card_insert_of_notMem h₀];omega)
  exact h' _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy) _ (mem_insert_self ..) hxy hxw hyw hc

/-- An affine perturbation which fixes one coordinate layer pointwise. -/
def shift (u : Param d) (i : Fin d) (c : Fin q) (z : ℂ) : Param d := fun p =>
  let a := if p.1 then z.im else z.re
  u p + match p.2 with
    | none => -a * c.val
    | some j => if j = i then a else 0

theorem project_shift (i : Fin d) (c : Fin q) (z : ℂ) (x : Point d q) :
    project (shift u i c z) x = project u x + ((x i).val - (c.val:ℝ)) • z := by
  apply Complex.ext <;> simp [project,linear,shift,add_mul,sum_add_distrib,ite_mul] <;> ring

theorem Generic.extension (g : Generic u q) (hs : OnConic (S.image (project u)))
    (i : Fin d) (c : Fin q) {x : Point d q} (hx : x ∈ S) (hne : x i ≠ c) (w : ℂ) :
    OnConic (insert w ((slice S i c).image (project u))) := by
  let r := ((x i).val:ℝ) - c.val
  have hr : r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hne)
  let z := r⁻¹ • (w - project u x)
  have he : project (shift u i c z) x = w := by
    rw [project_shift]
    change project u x + r • (r⁻¹ • (w - project u x)) = w
    rw [smul_inv_smul₀ hr,add_sub_cancel]
  have hh : insert w ((slice S i c).image (project u)) ⊆ S.image (project (shift u i c z)) := by
    refine insert_subset (mem_image.mpr ⟨x,hx,he⟩) ?_
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hi⟩ := mem_filter.mp ha
    exact mem_image.mpr ⟨a,ha,by simp [project_shift,hi]⟩
  obtain ⟨a,b,c',d',e,f,hn,h⟩ := g.conic S hs (shift u i c z)
  exact ⟨a,b,c',d',e,f,hn,fun _ hy => h _ (hh hy)⟩

theorem Generic.conic_bound (g : Generic u q) (hq : 5 ≤ q) (hs : OnConic (S.image (project u))) :
    S.card ≤ 2*q := by
  by_contra! hn
  have hg := (g.lines (by omega) S).general_of_conic hs
    (by rw [card_image_of_injective _ g.inj];exact hn)
  obtain ⟨i,a,ha,b,hb,hi⟩ := varying (S:=S) (by omega)
  obtain ⟨c,hc⟩ := g.slice_many hs hn i
  have ht : General ((slice S i c).image (project u)) :=
    hg.mono (image_mono _ (filter_subset ..))
  obtain ⟨w,hw⟩ := fails_extension ht (by rw [card_image_of_injective _ g.inj];omega)
  by_cases he : a i = c
  · exact hw (g.extension hs i c hb (he ▸ hi.symm) w)
  exact hw (g.extension hs i c ha he w)

theorem Generic.all_conics (g : Generic u q) (hq : 5 ≤ q) (S : Finset (Point d q)) :
    ∀ T ⊆ S.image (project u), OnConic T → T.card ≤ 2*q := by
  intro T ht he
  obtain ⟨A,_,rfl⟩ := subset_image_iff.mp ht
  rw [card_image_of_injective _ g.inj]
  exact g.conic_bound hq he

end Directions.BandGap.Lift.Box
