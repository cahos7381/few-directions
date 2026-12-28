module

public import Directions.Occupancy.FourGeometry
public import Directions.Occupancy.RootIncidence
public import Directions.Occupancy.Fresh

/-!
# The two tangents adjacent to the vertex 1

Write j for the order of the ambient regular polygon. Delete −1 when
present and add the intersection of the tangents at the two neighbours
of 1. For j > 8 its real coordinate lies strictly between 1 and √2.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Apex

open Chord

def angle (j : ℕ) := 2*Real.pi / (j : ℝ)
def height (j : ℕ) := Real.cos (angle j)
def point (j : ℕ) : ℂ := (↑(height j) : ℂ)⁻¹
def base (j : ℕ) := (roots j).erase (-1)
def config (j : ℕ) := insert (point j) (base j)

variable {j : ℕ} {x t : ℂ}

theorem angle_pos (hj : 0 < j) : 0 < angle j := by
  unfold angle
  positivity

theorem pow_re (j k : ℕ) : ((edge j)^k).re = Real.cos (k * angle j) := by
  have he : (k : ℂ) * (2*Real.pi*I / (j : ℂ)) = ((k * angle j : ℝ) : ℂ) * I := by
    unfold angle
    push_cast
    ring
  rw [edge,← exp_natCast_mul,he,exp_ofReal_mul_I_re]

theorem edge_re (j : ℕ) : (edge j).re = height j := by
  simpa only [pow_one,Nat.cast_one,one_mul,height] using pow_re j 1

theorem max_re (hj : 1 < j) (hx : x ∈ roots j) (hne : x ≠ 1) :
    x.re ≤ height j := by
  have hj' : 0 < j := by omega
  have : NeZero j := ⟨hj'.ne'⟩
  obtain ⟨k,hk,rfl⟩ := (edge_root hj').eq_pow_of_pow_eq_one ((mem_roots hj').mp hx)
  have hk' : 0 < k := Nat.pos_of_ne_zero (fun e => hne (by rw [e,pow_zero]))
  rw [pow_re,height]
  have ha := angle_pos hj'
  have hc : (j : ℝ)*angle j = 2*Real.pi := by
    unfold angle
    rw [mul_div_cancel₀ _ (by positivity : (j : ℝ) ≠ 0)]
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk'
  have hk₂ : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
  by_cases h : k*angle j ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ha.le h (by nlinarith)
  rw [← Real.cos_two_pi_sub (k * angle j)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi ha.le (by linarith) (by nlinarith)

theorem height_bounds (hj : 8 < j) : 0 < height j ∧ height j < 1 ∧ 1 < 2*(height j)^2 := by
  have hπ := Real.pi_pos
  have hj' : (8 : ℝ) < j := by exact_mod_cast hj
  have ha := angle_pos (j := j) (by omega)
  have hb : angle j < Real.pi/4 := by
    rw [angle,div_lt_iff₀ (by positivity : 0 < (j : ℝ))]
    nlinarith
  unfold height
  have hc := Real.cos_pos_of_mem_Ioo (x := 2*angle j) ⟨by linarith,by linarith⟩
  rw [Real.cos_two_mul] at hc
  have hd := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith) ha
  rw [Real.cos_zero] at hd
  exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩,hd,by linarith⟩

theorem point_real (j : ℕ) : point j = ((height j)⁻¹ : ℝ) := by simp [point]
theorem point_conj (j : ℕ) : conj (point j) = point j := by simp [point]

theorem outside (hj : 8 < j) : 1 < ‖point j‖ := by
  obtain ⟨h,h',_⟩ := height_bounds hj
  rw [point,norm_inv,Complex.norm_of_nonneg h.le]
  exact one_lt_inv₀ h |>.mpr h'

theorem nonright (hj : 8 < j) : point j * conj (point j) ≠ 2 := by
  obtain ⟨h,_,h'⟩ := height_bounds hj
  intro he
  rw [point_conj,point,← mul_inv,inv_eq_iff_eq_inv,← ofReal_mul] at he
  have h2 : height j * height j = (2 : ℝ)⁻¹ := by
    apply ofReal_injective
    simpa using he
  norm_num at h2
  nlinarith

theorem base_unit (hj : 0 < j) : Phase.UnitSet (base j) :=
  fun _ h => roots_unit hj (mem_erase.mp h).2

theorem one_base (hj : 0 < j) : (1 : ℂ) ∈ base j :=
  mem_erase.mpr ⟨by norm_num,one_mem_roots hj⟩

theorem off_base (hj : 8 < j) : point j ∉ base j :=
  fun h => (outside hj).ne' (base_unit (by omega) _ h)

theorem base_card (hj : 0 < j) : (base j).card = if Even j then j-1 else j := by
  unfold base
  by_cases h : Even j
  · have he : (-1 : ℂ) ∈ roots j := by rw [mem_roots hj,h.neg_one_pow]
    rw [ite_eq_left h,card_erase_of_mem he,card_roots hj]
  have he : (-1 : ℂ) ∉ roots j := by rw [mem_roots hj,(Nat.not_even_iff_odd.mp h).neg_pow];norm_num
  rw [ite_eq_right h,erase_eq_of_notMem he,card_roots hj]

theorem size (hj : 8 < j) : (config j).card = if Even j then j else j+1 := by
  rw [config,card_insert_of_notMem (off_base hj),base_card (by omega)]
  split <;> omega


theorem proj (j : ℕ) (x : ℂ) : (x * conj (point j)).re = x.re / height j := by
  rw [point_conj,point_real,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,div_eq_mul_inv]

theorem contacts (hj : 8 < j) :
    ∃ t ∈ base j, ∃ u ∈ base j, t ≠ u ∧ Touch (point j) t ∧ Touch (point j) u := by
  let t := edge j
  have ht : t ∈ roots j := (mem_roots (by omega)).mpr (edge_root (by omega)).pow_eq_one
  have he : t.re = height j := edge_re j
  obtain ⟨h,h',_⟩ := height_bounds hj
  have hu := roots_unit (by omega) ht
  have hc : conj t ∈ roots j := by
    rw [← inv_eq_of_mul_eq_one_right (unit_conj hu)]
    exact inv_mem_roots (by omega) ht
  have hh {x : ℂ} (hx : x.re = height j) : x ≠ -1 := by
    intro e
    rw [e,neg_re,one_re] at hx
    linarith
  have he' : (conj t).re = height j := by rw [conj_re,he]
  refine ⟨t,mem_erase.mpr ⟨hh he,ht⟩,conj t,mem_erase.mpr ⟨hh he',hc⟩,?_,?_,?_⟩
  · intro e
    have hc : t^2 = (1 : ℂ)^2 := by rw [one_pow,pow_two,← unit_conj hu]; exact congrArg (t*·) e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with h₁|h₁
    · rw [h₁,one_re] at he; exact h'.ne he.symm
    exact hh he h₁
  · rw [contact hu,proj,he,div_self h.ne']
  rw [contact (roots_unit (by omega) hc),proj,he',div_self h.ne']

theorem secant {y : ℂ} (hj : 8 < j) (hx : x ∈ base j) (hy : y ∈ base j)
    (hn : x ≠ y) (he : fan (point j) x = fan (point j) y) :
    Through (point j) x y := by
  have h₁ := base_unit (by omega) x hx
  have h₂ := base_unit (by omega) y hy
  have hpx : point j ≠ x := fun e => off_base hj (e.symm ▸ hx)
  have hpy : point j ≠ y := fun e => off_base hj (e.symm ▸ hy)
  have h := fan_chord hpx hpy hn he
  rw [code_chord h₂ h₁ hn.symm] at h
  have hp : partner (point j) x = y := by
    rw [partner,h,neg_neg,mul_div_cancel_right₀ _ (unit_ne h₁)]
  have h' := incidence h₁ hpx.symm
  rw [hp,mul_comm y x] at h'
  exact h'

theorem general (hj : 8 < j) : General (config j) := by
  have hp : 0 < j := by omega
  obtain ⟨t,ht,u,hu,hne,ht',hu'⟩ := contacts hj
  refine Filling.general_fan (base_unit hp) ?_
  intro x hx y hy he
  by_contra h
  have hsec := secant hj hx hy h he
  have heq := (ht'.dichotomy hu' hne hsec h hp (mem_erase.mp ht).2
    (mem_erase.mp hu).2 (mem_erase.mp hx).2 (mem_erase.mp hy).2).resolve_right
    (fun h' => nonright hj (ht'.square_radius hu' hne h'.1))
  have hxy : y = -x := by rw [heq,neg_neg]
  have hax := ht'.axis hu' hne (x := x) (by rwa [← hxy])
  have h0 : point j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (outside hj))
  have ha : x^2 = (1 : ℂ)^2 := by
    apply mul_right_cancel₀ h0
    rw [one_pow,one_mul,hax,← point_conj j]
    exact (ht'.axis_eq hu' hne).trans (point_conj j).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with h'|h'
  · exact (mem_erase.mp hy).1 (by rw [hxy,h'])
  exact (mem_erase.mp hx).1 h'

theorem single (hj : 8 < j) : SingleInterior (config j) 1 := by
  have hg := general hj
  have hp : 0 < j := by omega
  have he : 1 ∈ config j := mem_insert_of_mem (one_base hp)
  have hc := size hj
  have hlarge : 3 ≤ (config j).card := by split at hc <;> omega
  have h := (outside hj).ne'
  obtain ⟨t,ht,u,hu,hne,ht',hu'⟩ := contacts hj
  have hnv : ¬Vertex (config j) 1 := by
    refine behind ht' hu' hne (base_unit hp _ ht) (base_unit hp _ hu) norm_one h ?_
      (mem_insert_self ..) (mem_insert_of_mem ht) (mem_insert_of_mem hu)
    rw [proj,one_re,lt_div_iff₀ (height_bounds hj).1,one_mul]
    exact (height_bounds hj).2.1
  refine (single_iff_unique hg).mpr ⟨he,?_,?_⟩
  · by_contra hn
    exact hnv (hg.vertex_of_not_interior he hn (hg.hull_interior hlarge))
  intro x hx hi
  by_contra hn
  apply Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi
  rcases mem_insert.mp hx with h'|h'
  · subst x
    apply furthest hg (mem_insert_self ..) (norm_pos_iff.mp (zero_lt_one.trans (outside hj)))
    intro y hy
    rcases mem_insert.mp hy with rfl|hy'
    · exact le_rfl
    rw [base_unit hp _ hy']
    exact (outside hj).le
  have hx' := base_unit hp _ h'
  apply vertex_axis hg (mem_insert_of_mem h') (unit_ne hx')
  intro y hy
  rw [unit_conj hx',one_re,proj_swap]
  rcases mem_insert.mp hy with hy'|hy'
  · rw [hy',proj,div_le_iff₀ (height_bounds hj).1,one_mul]
    exact max_re (by omega) (mem_erase.mp h').2 hn
  have := (abs_le.mp (projection_le hx' (conj y))).2
  rwa [norm_conj,base_unit hp _ hy'] at this

end Apex

end Directions
