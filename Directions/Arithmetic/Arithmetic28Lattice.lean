module

public import Directions.Arithmetic.Arithmetic28Applications
public import Directions.Conic.PetalSample
public import Directions.Conic.JamisonNeighbors
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# A common integer realization of rotated regular hexagons

The step (1 + 4√3 i)/7 has modulus one and infinite order. The first k
hexagons fit on an integral ellipse after scaling the two coordinates
by 2·7^k and 2·7^k/√3. The same normalization handles antipodal pairs.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Classical Pointwise

namespace Directions.Arithmetic.Hex

open Phase Turn.Shapes Turn.Petals
variable {x y : ℂ} {k h i j n r : ℕ} {S : Finset ℂ}

/-- The integral module ℤ + √3 i ℤ. -/
def Box (x : ℂ) : Prop :=
  ∃ a b : ℤ, x.re = a ∧ x.im = (b:ℝ)*Real.sqrt 3

theorem sq_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem pos_three : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

theorem Box.mul (hx : Box x) (hy : Box y) : Box (x*y) := by
  obtain ⟨a,b,ha,hb⟩ := hx
  obtain ⟨c,d,hc,hd⟩ := hy
  refine ⟨a*c-3*b*d,a*d+b*c,?_,?_⟩
  · rw [mul_re,ha,hb,hc,hd]
    push_cast
    linear_combination -(b:ℝ)*(d:ℝ)*sq_three
  rw [mul_im,ha,hb,hc,hd]
  push_cast
  ring

theorem Box.neg (hx : Box x) : Box (-x) := by
  obtain ⟨a,b,ha,hb⟩ := hx
  exact ⟨-a,-b,by simp [ha],by simp [hb]⟩

theorem Box.nat (a : ℕ) : Box a := ⟨a,0,by simp,by simp⟩

theorem Box.pow (hx : Box x) (i : ℕ) : Box (x^i) := by
  induction i with
  | zero => rw [pow_zero];exact ⟨1,0,by simp,by simp⟩
  | succ i ih => rw [pow_succ];exact ih.mul hx

theorem box_three (hx : x^3=1) : Box (2*x) := by
  have he : (x-1)*(x^2+x+1)=0 := by linear_combination hx
  rcases mul_eq_zero.mp he with e|e
  · rw [sub_eq_zero.mp e,mul_one]
    exact ⟨2,0,by norm_num,by norm_num⟩
  have hr := congrArg Complex.re e
  have hi := congrArg Complex.im e
  simp only [sq,add_re,add_im,mul_re,mul_im,one_re,one_im,zero_re,zero_im] at hr hi
  have hv : (2*x.re+1)*x.im=0 := by linarith
  have hl : 2*x.re+1=0 := (mul_eq_zero.mp hv).resolve_right fun he => by
    rw [he] at hr
    nlinarith [sq_nonneg (2*x.re+1)]
  have hm : (2*x.im-Real.sqrt 3)*(2*x.im+Real.sqrt 3)=0 := by
    nlinarith [sq_three]
  rcases mul_eq_zero.mp hm with h|h
  · exact ⟨-1,1,by norm_num;linarith,by norm_num;linarith⟩
  exact ⟨-1,-1,by norm_num;linarith,by norm_num;linarith⟩

theorem box_six (hx : x^6=1) : Box (2*x) := by
  have he : (x^3-1)*(x^3+1)=0 := by linear_combination hx
  rcases mul_eq_zero.mp he with h|h
  · exact box_three (sub_eq_zero.mp h)
  have hy : (-x)^3=1 := by linear_combination -h
  simpa using (box_three hy).neg

def step : ℂ := ⟨1/7,4*Real.sqrt 3/7⟩

theorem step_unit : ‖step‖=1 := by
  have he : ‖step‖^2 = 1 := by
    rw [←normSq_eq_norm_sq,normSq_apply]
    unfold step
    dsimp
    nlinarith [sq_three]
  nlinarith [norm_nonneg step]

theorem step_box : Box (7*step) := by
  refine ⟨1,4,?_,?_⟩ <;> norm_num [step]
  ring

theorem step_order (hj : 0<j) : step^j≠1 := by
  intro he
  have hi (z : ℂ) (hz : z^j=1) : IsIntegral ℤ z :=
    (IsPrimitiveRoot.orderOf z).isIntegral (orderOf_pos_iff.mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨j,hj,hz⟩))
  have ht := (hi step he).add (hi (conj step) (by rw [←map_pow,he,map_one]))
  rw [Complex.add_conj] at ht
  obtain ⟨v,hv⟩ := ht.mem_range_ratCast_iff.mp ⟨2/7,by norm_num [step]⟩
  have hr := congrArg Complex.re hv
  norm_num [step] at hr
  have hl : (0:ℝ)<v := by linarith
  have hu : (v:ℝ)<1 := by linarith
  have hl' : (0:ℤ)<v := by exact_mod_cast hl
  have hu' : v<1 := by exact_mod_cast hu
  omega

theorem distinct (hh : 0<h) (n : ℕ) : Distinct (step^h) n := by
  intro j hj _
  rw [←pow_mul]
  exact step_order (Nat.mul_pos hh hj)

theorem box_layer (hh : 0<h) (hd : h∣6) (hx : x ∈ layers step h k) :
    Box (2*7^k*x) := by
  obtain ⟨i,hi,u,hu,rfl⟩ := mem_layers.mp hx
  have huv : u^6=1 := by
    obtain ⟨d,hd⟩ := hd
    rw [hd,pow_mul,(mem_roots hh).mp hu,one_pow]
  have h7 : Box (7:ℂ) := by simpa using Box.nat 7
  have he : 2*7^k*(step^i*u) = 7^(k-i)*((7*step)^i*(2*u)) := by
    rw [mul_pow,show (7:ℂ)^k = 7^(k-i)*7^i by rw [←pow_add,Nat.sub_add_cancel hi.le]]
    ring
  rw [he]
  exact (h7.pow _).mul ((step_box.pow _).mul (box_six huv))

def clear (k : ℕ) : PlaneMap :=
  changeAxes (2*7^k) 0 0 (2*7^k/Real.sqrt 3) 0 0 (by
    have := pos_three
    rw [zero_mul,sub_zero]
    positivity)

theorem clear_box (hx : Box (2*7^k*x)) :
    (∃ a : ℤ, (clear k x).re = a) ∧ (∃ b : ℤ, (clear k x).im = b) := by
  obtain ⟨a,b,ha,hb⟩ := hx
  have hn := pos_three.ne'
  have he : (2:ℂ)*7^k*x = ((2*7^k : ℝ):ℂ)*x := by push_cast; rfl
  rw [he,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at ha
  rw [he,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] at hb
  refine ⟨⟨a,?_⟩,⟨b,?_⟩⟩
  · simpa [clear] using ha
  simp only [clear,changeAxes_im,zero_mul,zero_add,add_zero]
  rw [div_mul_eq_mul_div,div_eq_iff hn]
  exact hb

theorem integer (hh : 0<h) (hd : h∣6) (hs : S⊆layers step h k) :
    IntegerPoints (S.image (clear k)) := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact clear_box (box_layer hh hd (hs hu))

theorem ellipse (hh : 0<h) (hs : S⊆layers step h k) :
    OnEllipse (S.image (clear k)) := by
  refine ⟨(clear k).symm,?_⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  rw [AffineEquiv.symm_apply_apply]
  exact layers_unit hh step_unit _ (hs hu)

theorem convex (he : OnEllipse S) : ∀ x∈S, Vertex S x := by
  obtain ⟨F,hF⟩ := he
  intro x hx
  rw [←vertex_iff F]
  apply extreme_of_unit _ (mem_image_of_mem F hx) (hF _ hx)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact (hF _ hz).le

end Directions.Arithmetic.Hex
