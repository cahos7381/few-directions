/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Projection.ProjectPlane
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.AffineConic

/-! Both alternatives in the affine projection criterion are sufficient. -/

variable {ι : Type*} {S : Finset ι} {V : Submodule ℝ (ι → ℝ)}
  {x y h u v : ι → ℝ} {a b c d e f : ι}

theorem conic_map (ht : OnConic (S.image (picture x y)))
    {a b c d p q : ℝ}
    (hu : ∀ i ∈ S, u i = a*x i+b*y i+p) (hv : ∀ i ∈ S, v i = c*x i+d*y i+q) :
    OnConic (S.image (picture u v)) := by
  by_cases hd : a*d-b*c = 0
  · by_cases h₁ : c ≠ 0 ∨ a ≠ 0
    · refine ⟨0,0,0,c,-a,a*q-c*p,by simp only [ne_eq,not_true_eq_false,false_or,neg_eq_zero]; tauto,?_⟩
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      simp only [picture,hu i hi,hv i hi]
      linear_combination -y i*hd
    by_cases h₂ : d ≠ 0 ∨ b ≠ 0
    · refine ⟨0,0,0,d,-b,b*q-d*p,by simp only [ne_eq,not_true_eq_false,false_or,neg_eq_zero]; tauto,?_⟩
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      simp only [picture,hu i hi,hv i hi]
      linear_combination x i*hd
    push Not at h₁ h₂
    refine ⟨0,0,0,1,0,-p,by simp,?_⟩
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    simp [picture,hu i hi,h₁.2,h₂.2]
  let F := changeAxes a b c d p q hd
  have he : S.image (picture u v) = (S.image (picture x y)).image F := by
    rw [image_image]
    apply image_congr
    intro i hi
    apply Complex.ext <;> simp [F,picture,hu i hi,hv i hi,changeAxes_re,changeAxes_im]
  rw [he]
  exact ht.image_affine F

theorem Flat.test (h : Flat S V x y) (ht : OnConic (S.image (picture x y)))
    (hu : u ∈ V) (hv : v ∈ V) : OnConic (S.image (picture u v)) := by
  obtain ⟨a,b,p,ha⟩ := h u hu
  obtain ⟨c,d,q,hc⟩ := h v hv
  exact conic_map ht ha hc

open Matrix in
theorem even_three (x y : ι → ℝ) (a b c : ι) :
    ∃ A B C D : ℝ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0) ∧
      ∀ i ∈ ({a,b,c} : Finset ι), A*(x i)^2+B*x i*y i+C*(y i)^2+D=0 := by
  let p : Fin 3 → ι := ![a,b,c]
  let M : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of fun i => ![(x (p i))^2,x (p i)*y (p i),(y (p i))^2,1]
  have hk : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨w,hw,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  rw [LinearMap.mem_ker,mulVecLin_apply] at hw
  refine ⟨w 0,w 1,w 2,w 3,?_,?_⟩
  · by_contra! hh
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hh
    apply h₀
    funext i
    fin_cases i <;> assumption
  have h (j : Fin 3) :
      w 0*(x (p j))^2+w 1*x (p j)*y (p j)+w 2*(y (p j))^2+w 3=0 := by
    have h' := congrFun hw j
    simp [M,mulVec,dotProduct,Fin.sum_univ_succ] at h'
    linear_combination h'
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact h 0
  · exact h 1
  exact h 2

theorem Paired.test (hp : Paired S V) (hx : x ∈ V) (hy : y ∈ V) :
    OnConic (S.image (picture x y)) := by
  obtain ⟨_,a,b,c,d,e,f,rfl,h⟩ := hp
  let r := (x c+x d)/2
  let s := (y c+y d)/2
  let u := fun i => x i-r
  let v := fun i => y i-s
  have h₀ : OnConic (({a,b,c,d,e,f} : Finset ι).image (picture u v)) := by
    obtain ⟨A,B,C,D,hn,hh⟩ := even_three u v a c e
    refine ⟨A,B,C,0,0,D,by simpa using hn,?_⟩
    have hr (i j : ι) (hi : i ∈ ({a,c,e} : Finset ι)) (hx : x i+x j = x c+x d)
        (hy : y i+y j = y c+y d) : A*(u j)^2+B*u j*v j+C*(v j)^2+D=0 := by
      have hu : u j = -u i := by unfold u r; linarith only [hx]
      have hv : v j = -v i := by unfold v s; linarith only [hy]
      rw [hu,hv]
      linear_combination hh _ hi
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    simp only [picture,zero_mul,add_zero]
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hh _ (by simp)
    · exact hr a _ (by simp) (h _ hx).1 (h _ hy).1
    · exact hh _ (by simp)
    · exact hr c _ (by simp) rfl rfl
    · exact hh _ (by simp)
    exact hr e _ (by simp) (h _ hx).2.symm (h _ hy).2.symm
  exact conic_map h₀ (a:=1) (b:=0) (c:=0) (d:=1) (p:=r) (q:=s)
    (fun i _ => by simp [u]) (fun i _ => by simp [v])


variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Finset E}
  {x y : E →ᵃ[ℝ] ℝ}

theorem value_add (l : E →ᵃ[ℝ] ℝ) (z v : E) :
    l (z+v) = l z + l.linear v := by
  rw [add_comm,add_comm (l z)]
  exact l.map_vadd z v

theorem Planar.flat (h : Planar S x y) : Flat S (forms E) x y := by
  obtain ⟨w,u,v,h⟩ := h
  rintro _ ⟨l,rfl⟩
  refine ⟨l.linear u,l.linear v,l w,?_⟩
  intro z hz
  conv_lhs => rw [h _ hz]
  simp only [value_add,map_smul,smul_eq_mul]
  ring

theorem Opposite.paired (h : Opposite S) : Paired S (forms E) := by
  obtain ⟨hn,a,b,c,d,e,f,hS,hab,hcd⟩ := h
  refine ⟨hn,a,b,c,d,e,f,hS,?_⟩
  rintro _ ⟨l,rfl⟩
  have hv (p : E) : l p = l 0 + l.linear p := by simpa using value_add l 0 p
  have h₁ := congrArg l.linear hab
  have h₂ := congrArg l.linear hcd
  rw [map_add,map_add] at h₁ h₂
  simp only [hv a,hv b,hv c,hv d,hv e,hv f]
  constructor <;> linarith only [h₁,h₂]

theorem Opposite.universal (h : Opposite S) : Universal S :=
  fun f g => h.paired.test (x:=⇑f) (y:=⇑g) ⟨f,rfl⟩ ⟨g,rfl⟩

theorem Planar.universal (h : Planar S x y) (ht : OnConic (S.image (picture x y))) :
    Universal S :=
  fun f g => h.flat.test ht (u:=⇑f) (v:=⇑g) ⟨f,rfl⟩ ⟨g,rfl⟩

/-- Classification of point sets with a general-position affine view
whose every affine view lies on a possibly degenerate conic. -/
theorem universal_iff (hn : 6 ≤ S.card) (hg : Good S x y) :
    Universal S ↔ (Planar S x y ∧ OnConic (S.image (picture x y))) ∨ Opposite S := by
  constructor
  · intro h
    exact (h.classification hn hg).imp_left (fun ht => ⟨ht,h x y⟩)
  rintro (⟨hp,ht⟩|h)
  · exact hp.universal ht
  exact h.universal

end Directions.BandGap.Lift.AffineConic
