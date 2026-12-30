module

public import Addenda.Configurations.MissedEscape

/-!
# Choosing the grid model fixing the distinguished vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Missed

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid Turn.Copy
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
    {n m i j k l N J : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ}


theorem pinned (hu : UnitSet A) (hc : 1∈A) :
    ∃ N : ℕ,0<N ∧ N≤ceilingSize A.card ∧
    ∃ U V : ℂ → ℂ,U 1=1 ∧ A.image U⊆roots N ∧ Copy.Match A U V := by
  let a : A := ⟨1,hc⟩
  have hf : AngleGrid.normalized a (fun x : A => Copy.turns 1 x) :=
    ⟨turns_self (hu 1 hc),fun _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩⟩
  obtain ⟨N,hN,hb,z,hn,h⟩ := finite_model hf
  rw [Fintype.card_coe] at hb
  let g := fractions N (fun x : ℂ => if hx : x∈A then z ⟨x,hx⟩ else 0)
  have hg : record A (Copy.turns 1) g := by
    intro i hi j hj k hk l hl
    simpa only [sums,g,fractions,dite_eq_left hi,dite_eq_left hj,dite_eq_left hk,dite_eq_left hl] using
      h ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩
  obtain ⟨V,hV⟩ := hg.transport hu hc
  have h₁ : g 1=0 := by simpa only [g,a,fractions,dite_eq_left hc] using hn.1
  refine ⟨N,hN,hb,Copy.ray 1 g,V,by rw [Copy.ray,h₁,point_zero,one_mul],?_,hV⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  simp only [Copy.ray,one_mul,g,fractions,dite_eq_left hx]
  exact point_root hN (z ⟨x,hx⟩)

theorem smaller (o : Copy.Match T U V) (ha : A⊆T) : Copy.Match A U V := by
  have ht : A*A⊆T*T := mul_subset_mul ha ha
  exact ⟨o.inj.mono ha,fun x hx y hy => o.prod _ (ha hx) _ (ha hy),o.labels.mono ht,
    fun s hs t ht' u hu => o.triple _ (ht hs) _ (ht ht') _ (ht hu)⟩

theorem preserve (o : Copy.Match T U V) (ha : A⊆T) (hu : UnitSet A)
    (hv : UnitSet (A.image U)) (h₀ : 1∈A) (h₁ : U 1=1)
    (hx : x∈A) (hs : s∈products A) (hs' : s∈T) (h : x*s∉products A) :
    escape (A.image U) := by
  have he : V s=U s := by simpa only [mul_one,h₁] using o.prod s hs' 1 (ha h₀)
  have hp := (smaller o ha).image_eq hu hv
  rw [escape,←hp]
  refine ⟨U x,mem_image_of_mem _ hx,U s,mem_image.mpr ⟨s,hs,he⟩,?_⟩
  rw [←o.prod _ (ha hx) _ hs']
  intro hd
  obtain ⟨t,ht,he⟩ := mem_image.mp hd
  have ht' : t∈T*T := mul_subset_mul ha ha (to_full hu ht)
  have ht₀ := o.labels ht' (mul_mem_mul (ha hx) hs') he
  exact h (ht₀ ▸ ht)

end Turn.Missed

end Directions
