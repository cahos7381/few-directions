/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.FanSums

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ScaledFan

variable {P : Finset ℂ} (C : ScaledFan P) {i j : ℤ} {a b t : ℝ}

theorem right_A (i : ℤ) : C.A i = (radii P (-C.e i)).image (fun x => x / C.v i) := by
  rw [← C.A_turn i,A,C.R_turn,C.u_turn]

theorem sat (i : ℤ) : ∃ V, Saturated (C.A i) (C.A (i+1)) V := by
  obtain ⟨V,h,_⟩ := C.gaps.sat i
  let t := C.v (i+1) / C.u i
  have ht : 0 < t := div_pos (C.vpos _) (C.upos _)
  refine ⟨V.image (t * ·),⟨⟨⟨1,C.A_one _⟩,⟨1,C.A_one _⟩,
    fun _ => C.A_pos,fun _ => C.A_pos,?_⟩,?_⟩⟩
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rw [C.right_A] at hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨_,h.hit a ha b hb,?_⟩
    unfold t
    have hu := (C.upos i).ne'
    have hv := (C.vpos (i+1)).ne'
    have h' := (h.positive b hb).ne'
    field_simp
  rw [card_image_of_injective _ (fun _ _ hh => mul_left_cancel₀ ht.ne' hh),
      C.A_count,C.A_count,← C.rcount (i+1),C.R_turn]
  exact h.full

theorem gap (i : ℤ) (w : ℂ) (hw : code w ∈ codes P) (hx : 0 < det (C.p i) w)
    (hy : 0 < det w (C.p (i+1))) :
    ∃ a ∈ C.A i, ∃ b ∈ C.A (i+1), ∃ r : ℝ, 0 < r ∧
      w = r • (a • C.p i + b • C.p (i+1)) := by
  rw [p,det_smul_left] at hx
  rw [p,det_smul_right] at hy
  obtain ⟨a,ha,b,hb,r,hr,h⟩ := C.gaps.gap i w hw
    (pos_of_mul_pos_right hx (C.mpos _).le) (pos_of_mul_pos_right hy (C.mpos _).le)
  have hb' : b / C.v (i+1) ∈ C.A (i+1) := by
    rw [C.right_A]
    exact mem_image_of_mem _ hb
  refine ⟨_,mem_image_of_mem _ ha,_,hb',r*C.front i,mul_pos hr (C.front_pos _),?_⟩
  have he : C.back (i+1) = C.front i := (C.swap (j:=i+1) (i:=i) (by rw [Int.odd_iff];omega)).2
  rw [mul_smul,smul_add,C.forward,div_mul_cancel₀ _ (C.upos _).ne',← he]
  have hg := C.reverse (i+1) (b / C.v (i+1))
  rw [div_mul_cancel₀ _ (C.vpos _).ne',smul_neg,neg_inj] at hg
  rw [hg]
  exact h

def indexed : IndexedSpokes where
  s := C.s
  p := C.p
  A := C.A
  T := C.T
  D := codes P
  two := C.two
  scale := C.scale
  odd := C.odd
  ne := C.p_ne
  turn := C.p_turn
  period := C.A_turn
  order := fun _ _ => C.p_order
  one := C.A_one
  least := fun _ _ => C.A_least
  along := C.along
  sat := C.sat
  gap := C.gap
  evenDir := fun _ _ h h' he _ ha _ hb => C.even_dir h h' he ha hb
  oddDir := fun _ _ h h' he _ ha _ hb => C.odd_dir h h' he ha hb

theorem d_eq (i : ℤ) : C.indexed.d i = (radii P (C.e i)).card := C.A_count i

theorem total : P.card = 2*C.indexed.weight + 1 := by
  rw [C.count,IndexedSpokes.weight]
  simp_rw [C.d_eq]
  rfl

end ScaledFan

end Directions.Critical
