module

public import Directions.Margin.TorsionRational

/-!
# Covering a reducible double fan by two fractional linear graphs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion

open Polynomial
variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {p q : ℂ} {h : ℕ}

/-- Only the coordinate-wise injections are needed. -/
structure Sample (T : Finset ι) (x y : ι → ℂ) (p q : ℂ) (h : ℕ) : Prop where
  pos : 0 < h
  fst : Set.InjOn x ↑T
  snd : Set.InjOn y ↑T
  arc : Arcs T x y h
  nz : p ≠ 0
  off : ‖p‖ ≠ 1
  nz' : q ≠ 0
  off' : ‖q‖ ≠ 1
  ne : p^2 ≠ q^2
  eqn : ∀ i ∈ T, rel p q (x i) (y i)

theorem Sample.sub (a : Sample T x y p q h) (hS : S ⊆ T) : Sample S x y p q h :=
  ⟨a.pos,a.fst.mono (coe_subset.mpr hS),a.snd.mono (coe_subset.mpr hS),
   a.arc.sub hS,
   a.nz,a.off,a.nz',a.off',a.ne,fun i hi => a.eqn i (hS hi)⟩

theorem fan_value {t : ℂ} (ht : ‖t‖ = 1) (hp : ‖p‖ ≠ 1) :
    1-conj p*t ≠ 0 ∧ fan p t*(1-conj p*t) = t*(t-p) := by
  have e := circleRatio_at one_ne_zero one_ne_zero ht (show t ≠ p from fun h => hp (h ▸ ht))
  simpa only [circleRatio, one_pow, one_mul, div_one] using And.intro e.den e.eq

/-- A rational root over the field of rational functions. -/
def Splits (p q : ℂ) : Prop :=
  ∃ N D : ℂ[X], D ≠ 0 ∧ poly p q N D = 0

theorem Sample.branch {N D : ℂ[X]} (a : Sample T x y p q h) (hD : D ≠ 0)
    (he : poly p q N D = 0)
    (hs : ∀ i ∈ T, D.eval (x i) ≠ 0 ∧ D.eval (x i)*y i = N.eval (x i)) :
    T.card ≤ 18 := by
  obtain ⟨g,n,d,hg,h₁,h₂,h₃⟩ := reduce (N := N) hD
  rw [h₁,h₂] at he
  apply graph a.pos a.fst a.snd a.arc a.off a.nz' a.off' a.ne h₃ (cancel hg he)
  intro i hi
  obtain ⟨hv,ht⟩ := hs i hi
  rw [h₂,eval_mul] at hv ht
  rw [h₁,eval_mul,mul_assoc] at ht
  exact ⟨right_ne_zero_of_mul hv,mul_left_cancel₀ (left_ne_zero_of_mul hv) ht⟩

theorem Sample.den_ne {N D : ℂ[X]} (a : Sample T x y p q h)
    (hc : IsCoprime N D) (he : poly p q N D = 0)
    (i) (hi : i ∈ T) : D.eval (x i) ≠ 0 := by
  intro h
  have hn : N.eval (x i) = 0 := by
    have hv := congrArg (eval (x i)) he
    simp [poly,h,den,(fan_value (a.arc.left i hi) a.off).1] at hv
    exact hv
  obtain ⟨u,v,hu⟩ := hc
  have := congrArg (eval (x i)) hu
  simp [h,hn] at this

theorem Sample.two_graphs (a : Sample T x y p q h) (hs : Splits p q) : T.card ≤ 36 := by
  classical
  obtain ⟨N,D,hD,he⟩ := hs
  obtain ⟨g,n,d,hg,rfl,rfl,hc⟩ := reduce (N := N) hD
  have hd := right_ne_zero_of_mul hD
  have hr := cancel hg he
  have hv := a.den_ne hc hr
  let U := T.filter (fun i => d.eval (x i)*y i = n.eval (x i))
  have hu : U ⊆ T := filter_subset ..
  have h₁ := (a.sub hu).branch hd hr (fun i hi => ⟨hv i (hu hi),(mem_filter.mp hi).2⟩)
  let m := -(mid p q*d+den p*n)
  let w := den p*d
  have hw : w ≠ 0 := mul_ne_zero (Torsion.den_ne _) hd
  have hm : poly p q m w = 0 := by
    unfold poly at hr ⊢
    unfold m w
    linear_combination (den p)^2*hr
  have h₂ := (a.sub (show T \ U ⊆ T from sdiff_subset)).branch hw hm (by
    intro i hi
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    have hn : d.eval (x i)*y i ≠ n.eval (x i) := fun e => hni (mem_filter.mpr ⟨hi,e⟩)
    have hf : eval (x i) (den p) ≠ 0 := by
      simpa [den] using (fan_value (a.arc.left i hi) a.off).1
    rw [show w = den p*d from rfl,eval_mul]
    refine ⟨mul_ne_zero hf (hv i hi),?_⟩
    have h₃ := congrArg (eval (x i)) hr
    have h₄ := a.eqn i hi
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    unfold rel at h₄
    simp only [poly,m,mid,den,num,eval_mul,eval_sub,eval_pow,eval_add,eval_X,eval_C,
      eval_neg,eval_zero,eval_one] at h₃ ⊢
    linear_combination (eval (x i) d)^2*h₄-h₃)
  rw [card_sdiff_of_subset hu] at h₂
  omega

end Torsion

end Directions
