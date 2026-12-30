module

public import Addenda.Counting.SpectFamily

/-!
# Moving along any axis avoiding the vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical
open Cardinal

namespace Spectrum

variable {O P A B X : Finset ℂ} {D : Set (Finset ℂ)} {h n m k j d r : ℕ}
variable {p q u v x y z t w : ℂ}

open Chord

def misses (h : ℕ) (q : ℂ) := ∀ x ∈ roots h, x^2 ≠ q

theorem no_vertex (hh : 0 < h) (hq : q ∉ roots h) : misses h q := by
  intro x hx he
  exact hq (by rw [←he,pow_two];exact mul_mem_roots hh hx hx)

theorem no_chord (hp : p ≠ 0) (hn : misses h (code p)) (he : p ∉ seats h (code p))
    (hx : x ∈ roots h) (hy : y ∈ roots h) : ¬ Through p x y := by
  intro hc
  have hxy : x+y ≠ 0 := by
    intro ht
    have heq : y = -x := eq_neg_of_add_eq_zero_left (by rw [add_comm];exact ht)
    apply hn x hx
    rw [code,eq_div_iff (by simpa using hp)]
    rw [heq] at hc
    unfold Through at hc
    linear_combination -hc
  exact he (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,solve hc hp hxy⟩)

theorem free (hh : 40 < h) (hv : Even h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hn : misses h (code p)) (he : p ∉ seats h (code p)) :
    Hidden.Pair (Twin.config h p) (roots h) p h ∧
    (lines (Twin.config h p)).card = 2*h + (if code p ∈ roots h then 0 else 1) := by
  have ht : 0 < h := by omega
  have hg : General (Twin.config h p) := by
    apply Twin.general_opposite ht hv hp ho
    intro x hx y hy e
    by_contra h
    exact no_chord hp hn he hx hy
      (Twin.secant_of_fan ho (roots_unit ht hx) (roots_unit ht hy) h e)
  have a := good hh hv hg hp ho
  have hs : Polar.shared h p (roots h) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,hc⟩ := shared_full a hx
    exact no_chord hp hn he hx hx hc
  have hb := Polar.identity a
  rw [hs,card_empty,both_full ht hv,card_roots ht] at hb
  exact ⟨a,by omega⟩


theorem along_radius (hh : 40 < h) (hv : Even h) (hu : u ≠ 0)
    (hn : misses h (code u)) :
    ∃ s : Set ℝ, Cardinal.mk s = 𝔠 ∧ ∃ f : ℝ → ℂ, Set.InjOn f s ∧ ∀ r ∈ s,
      Hidden.Pair (Twin.config h (f r)) (roots h) (f r) h ∧
      (lines (Twin.config h (f r))).card = 2*h+(if code u ∈ roots h then 0 else 1) ∧
      code (f r) = code u := by
  let f := fun r : ℝ => r • u
  let S := Set.Ioo (1/‖u‖) (1/‖u‖+1)
  have hi : Set.InjOn f S := (smul_left_injective ℝ hu).injOn
  have hc : Cardinal.mk S = 𝔠 := mk_Ioo_real (by linarith)
  obtain ⟨T,ht,hT,he⟩ := excise hc hi (seats h (code u))
  refine ⟨T,hT,f,hi.mono ht,?_⟩
  intro r hr
  have hz := norm_pos_iff.mpr hu
  have hr' : 1/‖u‖ < r := (ht hr).1
  have h₁ : 0 < r := (by positivity : 0 < 1/‖u‖).trans hr'
  have h₂ : 1 < ‖f r‖ := by
    rw [show f r = r • u by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos h₁]
    exact (div_lt_iff₀ hz).mp hr'
  have h₃ : code (f r) = code u := code_smul u h₁.ne'
  obtain ⟨a,hd⟩ := free hh hv (norm_pos_iff.mp (zero_lt_one.trans h₂)) h₂.ne'
    (by rwa [h₃]) (by rw [h₃];exact he r hr)
  rw [h₃] at hd
  exact ⟨a,hd,h₃⟩

theorem high_four (hh : 40 < h) (hv : Even h) :
    Cardinal.mk (classes (h+2) 4 (Triple.value h)) = 𝔠 := by
  have b : Twin.Admissible h 1 := ⟨⟨by decide,by omega⟩,hv,by decide,by omega⟩
  have hq := b.valid
  have hg := Triple.Deletion.grid hq (by omega)
  obtain ⟨S,hS,f,hi,hf⟩ := along_radius hh hv hq.nz (fun _ hx => hg.pair.axis_ne hx)
  refine many (h := h) (by omega) hS hi ?_
  intro r hr
  obtain ⟨a,hd,he⟩ := hf r hr
  rw [ite_eq_left hq.axis] at hd
  exact valid a (by omega) (value_old a (by rw [he];exact hq.axis))

theorem new_three (hh : 40 < h) (hv : Even h) (hu : u ≠ 0) (hc : code u ∉ roots h) :
    Cardinal.mk (classes (h+2) 3 (floorCount h + extra (roots h) (code u))) = 𝔠 := by
  obtain ⟨S,hS,f,hi,hf⟩ := along_radius hh hv hu (no_vertex (by omega) hc)
  refine many (h := h) (by omega) hS hi ?_
  intro r hr
  obtain ⟨a,hd,he⟩ := hf r hr
  rw [ite_eq_right hc] at hd
  exact valid a (by omega) (by rw [full a,he])

end Spectrum

end Trace

end Directions
