/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticExceptions

/-!
# Weighted cosine classes for orders divisible by four
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace External
open Chord _root_.Directions.Polar
variable {p : ℂ} {V : Finset ℂ}

open scoped ComplexConjugate

theorem many_lines (hv : ∀ x ∈ V, partner p (partner p x)=x)
    (hn : 2<Fu.weight p V) : ∃ x∈V, ∃ y∈V, y≠x ∧ y≠partner p x := by
  unfold Fu.weight at hn
  have hle := card_filter_le V (fun x => partner p x=x)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<V.card by omega)
  refine ⟨x,hx,?_⟩
  by_contra! h
  have hs : V ⊆ {x,partner p x} := by
    intro y hy
    simp only [mem_insert,mem_singleton]
    exact (eq_or_ne y x).imp_right (h y hy)
  by_cases ht : partner p x=x
  · rw [ht,pair_eq_singleton] at hs
    have := card_le_card hs
    rw [card_singleton] at this
    omega
  have he : (V.filter fun y => partner p y=y)=∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    rcases mem_insert.mp (hs hy) with rfl|h'
    · exact ht he
    rw [mem_singleton] at h'
    rw [h',hv x hx] at he
    exact ht he.symm
  rw [he,card_empty,add_zero] at hn
  exact hn.not_ge ((card_le_card hs).trans card_le_two)

theorem sign_sum (hm : 0<m) (p : ℂ) :
    Fu.weight p (hits (2*m) p)= Fu.diagonal m p 1 + Fu.diagonal m p (-1) +
      (Fu.sector m p 1 (-1)).card + (Fu.sector m p (-1) 1).card := by
  have hc := Fu.cut (T:=hits (2*m) p) (y:=partner p) hm
    (fun _ hx => (mem_hits.mp hx).2.1)
  have hf (t : ℂ) : (Fu.sector m p 1 t).card + (Fu.sector m p (-1) t).card =
      (Fu.halfClass (hits (2*m) p) (partner p) m t).card :=
    Fu.cut (y:=id) hm (fun _ hx => (mem_hits.mp (mem_filter.mp hx).1).1)
  have h₁ := hf 1
  have h₂ := hf (-1)
  let U := (hits (2*m) p).filter fun x => partner p x = x
  have hu := Fu.cut (T:=U) (y:=id) hm (fun _ hx => (mem_hits.mp (mem_filter.mp hx).1).1)
  have he (s : ℂ) : Fu.halfClass U id m s =
      (Fu.sector m p s s).filter fun x => partner p x = x := by
    ext x
    simp only [U,Fu.sector,Fu.halfClass,mem_filter,Fu.mem_cell,id_eq]
    by_cases hh : partner p x = x
    · simp [hh]
    simp [hh]
  rw [he,he] at hu
  unfold U at hu
  unfold Fu.diagonal Fu.weight Fu.sector at *
  omega

theorem identify_chart {A₀ B₀ u v : ℂ}
    (hs : a*a=1) (hx : Through p x u) (hy : Through p y v) (h₁ : y≠x) (h₂ : y≠u)
    (he : A₀+(a*x)*(a*u)*B₀=a*x+a*u) (hf : A₀+(a*y)*(a*v)*B₀=a*y+a*v) :
    A₀=a*p ∧ B₀=a*conj p := by
  have hn := sub_ne_zero.mpr (different hx hy h₁ h₂)
  unfold Through at *
  have hb : B₀=a*conj p := by
    apply mul_left_cancel₀ hn
    linear_combination he-hf-a*hx+a*hy-(x*u-y*v)*B₀*hs
  refine ⟨?_,hb⟩
  linear_combination he-a*hx-x*u*B₀*hs-x*u*hb

theorem weighted_coset (hm : 0<m) (he : Even m) (ho : ‖p‖≠1)
    (hn : 8<Fu.weight p (hits (2*m) p)) :
    ∃ t : ℂ, ∀ x∈hits (2*m) p, x^m=t ∧ (partner p x)^m=t := by
  have hh : 0<2*m := by omega
  have hc : (m+1).Coprime (2*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_two_right,Nat.odd_iff]
      rw [Nat.even_iff] at he
      omega
    rw [Nat.coprime_self_add_left];exact Nat.coprime_one_left _
  have ht := tangent_bound ho (T:=hits (2*m) p) (fun _ hx => roots_unit hh (mem_hits.mp hx).1)
  obtain ⟨A₀,B₀,h⟩ := transfer hh ho hc (by unfold Fu.weight at hn;omega)
  have hi {x a b : ℂ} (hx : x∈Fu.sector m p a b) :
      A₀+(a*x)*(b*partner p x)*B₀=a*x+b*partner p x := by
    obtain ⟨hx,hu,hv⟩ := Fu.mem_cell.mp hx
    simp only [id_eq] at hu
    simpa only [pow_succ,hu,hv] using h x hx
  have hf (a b : ℂ) (ha : a≠0) (hb : b*b=1) (hn : a≠b) :
      (Fu.sector m p a b).card ≤ 2 := by
    by_contra! hc'
    exact hn (quadratic_case hh ho ha hb (fun _ hx => (Fu.mem_cell.mp hx).1) hc'
      (fun _ hx => hi hx)).1
  have h₁ := hf 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := hf (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  rw [sign_sum hm] at hn
  obtain ⟨a,ha,hb⟩ : ∃ a : ℂ, a*a=1 ∧ 2<Fu.diagonal m p a := by
    by_cases hd : 2<Fu.diagonal m p 1
    · exact ⟨1,by norm_num,hd⟩
    exact ⟨-1,by norm_num,by omega⟩
  obtain ⟨x,hx,y,hy,hxy,hyx⟩ := many_lines
    (fun _ hu => (Fu.swap_hit hh ho (Fu.mem_cell.mp hu).1).2) hb
  obtain ⟨rfl,rfl⟩ := identify_chart ha (hit_chord hh ho (Fu.mem_cell.mp hx).1)
    (hit_chord hh ho (Fu.mem_cell.mp hy).1) hxy hyx (hi hx) (hi hy)
  refine ⟨a,?_⟩
  intro x hx
  obtain ⟨hr,hu,hv⟩ := mem_hits.mp hx
  exact sign_pinned ha (unit_ne (roots_unit hh hr)) (unit_ne (roots_unit hh hu)) hv
    (half_sign hm hr) (half_sign hm hu) (hit_chord hh ho hx) (h x hx) ho

end External

end Directions.BandGap.Lift.Drop.Gram.Window
