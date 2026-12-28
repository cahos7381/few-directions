module

public import Directions.Reduction.JamisonUngar

/-!
# A finite chart for central and noncentral directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Charge

open Occupancy

variable {P V A B D C : Finset ℂ} {o a b c d e x y z u v : ℂ} {w M : ℂ → ℕ}

def coord (t : ℝ) (z : ℂ) := z.re + t*z.im

def loc (t : ℝ) (o x : ℂ) := coord t (x-o)

def chartAt (t : ℝ) (d : ℂ) := (Occupancy.axis d).im / coord t (Occupancy.axis d)

def separates (V : Finset ℂ) (t : ℝ) := Set.InjOn (coord t) (V : Set ℂ)

variable {t : ℝ}

theorem exists_separates (V : Finset ℂ) : ∃ t : ℝ, separates V t := by
  let bad := (V ×ˢ V).image fun p => (p.2.re-p.1.re)/(p.1.im-p.2.im)
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t,fun x hx y hy he => ?_⟩
  unfold coord at he
  by_cases h : x.im = y.im
  · rw [h] at he
    exact Complex.ext (add_right_cancel he) h
  exfalso
  apply ht
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,
    (div_eq_iff (sub_ne_zero.mpr h)).mpr (by dsimp;linarith)⟩

theorem coord_sub (t : ℝ) (x y : ℂ) : coord t (x-y) = coord t x - coord t y := by
  simp only [coord,sub_re,sub_im]
  ring

theorem coord_scale (t r : ℝ) (x : ℂ) : coord t (r • x) = r * coord t x := by
  simp only [coord,smul_re,smul_im,smul_eq_mul]
  ring

theorem separates.ne (hs : separates V t) (hx : x∈V) (hy : y∈V) (hn : x≠y) :
    coord t (x-y) ≠ 0 := by
  rw [coord_sub]
  exact sub_ne_zero.mpr (fun he => hn (hs hx hy he))

theorem separates.inj (hs : separates V t) (o : ℂ) :
    Set.InjOn (loc t o) (V : Set ℂ) := by
  intro x hx y hy he
  simp only [loc,coord_sub] at he
  exact hs hx hy (sub_left_inj.mp he)

theorem separates.axis_ne (hs : separates V t) (hd : d∈codes V) :
    coord t (Occupancy.axis d) ≠ 0 := by
  obtain ⟨ha,he⟩ := axis_spec hd
  obtain ⟨x,hx,y,hy,hn,h⟩ := mem_codes.mp hd
  obtain ⟨r,hr⟩ := (code_eq_iff (sub_ne_zero.mpr hn) ha).mp (h.trans he.symm)
  have hn' := hs.ne hx hy hn
  rw [←hr,coord_scale] at hn'
  exact right_ne_zero_of_mul hn'

theorem separates.chart_inj (hs : separates V t) :
    Set.InjOn (chartAt t) (↑(codes V) : Set ℂ) := by
  intro d hd e he h
  obtain ⟨ha,h₁⟩ := axis_spec hd
  obtain ⟨hb,h₂⟩ := axis_spec he
  rw [← h₁,← h₂,code_eq_iff_det ha hb]
  have heq := (div_eq_div_iff (hs.axis_ne hd) (hs.axis_ne he)).mp h
  unfold coord at heq
  unfold det
  linarith

theorem separates.eval (hs : separates V t) (hx : x∈V) (hy : y∈V) (hn : x≠y)
    (he : code (x-y) = d) : chartAt t d * coord t (x-y) = (x-y).im := by
  have hd := he ▸ code_sub_mem hx hy hn
  obtain ⟨ha,h₁⟩ := axis_spec (P:=V) (d:=d) hd
  obtain ⟨r,hr⟩ := (code_eq_iff (sub_ne_zero.mpr hn) ha).mp (he.trans h₁.symm)
  rw [←hr,coord_scale,smul_im,smul_eq_mul,chartAt,mul_left_comm,div_mul_cancel₀ _ (hs.axis_ne hd)]

end Charge
end Directions
