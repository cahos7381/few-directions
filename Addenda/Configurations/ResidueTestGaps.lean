module

public import Addenda.Configurations.ResidueTestProducts

/-!
# Cyclic distances detect both sides of a cut by integer comparisons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Residue

open Wiring Turn Phase Shapes Turn.Copy
variable {A B C : Finset ℕ} {P S T : Finset ℂ} {x y z : ℂ}
    {u n m i j k l N J s t b : ℕ} {F : PlaneMap}


open scoped Classical

theorem read_gap (hs : s<N) (t : ℕ) :
    Int.fract ((t:ℝ)/N-(s:ℝ)/N)=((gap N s t:ℕ):ℝ)/N := by
  have hN := Nat.zero_lt_of_lt hs
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  rw [gap,←reduce hN,Nat.cast_sub (by omega),Nat.cast_add]
  rw [show ((t:ℝ)+N-s)/N=(t:ℝ)/N-(s:ℝ)/N+1 by field_simp;ring,Int.fract_add_one]

theorem height_iff (hs : s<N) (ht : t<N) (hu : u<N) (hts : t≠s) (hus : u≠s) :
    height (vertex N s) (vertex N t)<height (vertex N s) (vertex N u) ↔
      gap N s t < gap N s u := by
  have hn : 0<(N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hs
  have h₁ := (vertex_inj ht hs).not.mpr hts
  have h₂ := (vertex_inj hu hs).not.mpr hus
  unfold vertex at *
  rw [height_arc h₁ h₂,read_gap hs,read_gap hs,div_lt_div_iff_of_pos_right hn,Nat.cast_lt]

theorem near_iff (hb : B⊆range N) (hs : s∈B) (ht : t∈B) :
    Near (B.image (vertex N)) (vertex N s) (vertex N t) ↔ neighbors N B s t := by
  have hr (i) (hi : i∈B) := mem_range.mp (hb hi)
  have hs' := hr s hs
  have ht' := hr t ht
  have he (u) (hu : u∈B) (v) (hv : v∈B) := vertex_inj (hr _ hu) (hr _ hv)
  constructor
  · rintro ⟨hne,d,hd,h⟩
    have hst := ne_of_apply_ne _ hne
    refine ⟨hst,?_⟩
    rcases lt_or_gt_of_ne hd with hneg|hpos
    · right
      intro u hu hus hut
      have hl := h _ (mem_image_of_mem _ hu) ((he u hu s hs).not.mpr hus)
        ((he u hu t ht).not.mpr hut)
      apply (height_iff hs' (hr u hu) ht' hus hst.symm).mp
      exact lt_of_not_ge fun hj => hl.not_ge (mul_le_mul_of_nonpos_left hj hneg.le)
    left
    intro u hu hus hut
    have hl := h _ (mem_image_of_mem _ hu) ((he u hu s hs).not.mpr hus)
      ((he u hu t ht).not.mpr hut)
    exact (height_iff hs' ht' (hr u hu) hst.symm hus).mp ((mul_lt_mul_iff_right₀ hpos).mp hl)
  rintro ⟨hst,h|h⟩
  · refine ⟨(he s hs t ht).not.mpr hst,1,one_ne_zero,?_⟩
    intro z hz hzs hzt
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    rw [one_mul,one_mul,height_iff hs' ht' (hr u hu) hst.symm (ne_of_apply_ne _ hzs)]
    exact h u hu (ne_of_apply_ne _ hzs) (ne_of_apply_ne _ hzt)
  refine ⟨(he s hs t ht).not.mpr hst,-1,by norm_num,?_⟩
  intro z hz hzs hzt
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  rw [neg_one_mul,neg_one_mul,neg_lt_neg_iff,
    height_iff hs' (hr u hu) ht' (ne_of_apply_ne _ hzs) hst.symm]
  exact h u hu (ne_of_apply_ne _ hzs) (ne_of_apply_ne _ hzt)

end Turn.Residue

end Directions
