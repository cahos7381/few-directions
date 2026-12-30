module

public import Addenda.Configurations.AxisSplit
public import Directions.Margin.TorsionTransport

/-!
# Exact classification when cubing permutes the roots of unity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

theorem vertex_power (hh : 0 < h) (he : n.Coprime h) (hp : p ∈ roots h)
    (ha : a ∈ roots h) (hb : b ∈ roots h) (hc : c ∈ roots h) (hd : d ∈ roots h)
    (h₁ : vertexSum a b c d p = 0) :
    vertexSum (a^n) (b^n) (c^n) (d^n) (p^n) = 0 := by
  obtain ⟨f,hf,hpow⟩ := Torsion.transport hh he (one_ne_zero : (1:ℂ) ≠ 0)
  have h' (x) (hx : x ∈ roots h) : f x = x^n := by
    simpa only [hf,mul_one] using hpow x hx 1
  have e := congrArg f h₁
  simp only [vertexSum,mul_add,mul_assoc,map_zero,map_add,hpow _ hp,hpow _ ha,
    hpow _ hb,hpow _ hc,h' _ ha,h' _ hb,h' _ hc,h' _ hd] at e ⊢
  exact e

theorem cancel_cubes {f g j k : ℂ} (h₁ : f+g+j+k = 0) (h₂ : f^3+g^3+j^3+k^3 = 0) :
    f+g = 0 ∨ f+j = 0 ∨ f+k = 0 := by
  have he : (f+g)*(f+j)*(f+k) = 0 := by
    have he : k = -(f+g+j) := by linear_combination h₁
    rw [he] at h₂ ⊢
    linear_combination h₂/3
  simpa only [mul_eq_zero,or_assoc] using he

theorem cancel_vertex (h₁ : vertexSum a b c d p = 0)
    (h₂ : vertexSum (a^3) (b^3) (c^3) (d^3) (p^3) = 0) :
    (a+b)*(p+c*d) = 0 ∨ (a+c)*(p+b*d) = 0 ∨ (a+d)*(p+b*c) = 0 := by
  have h : (p*a+b*c*d)+(p*b+a*c*d)+(p*c+a*b*d)+(p*d+a*b*c) = 0 := by
    unfold vertexSum at h₁;linear_combination h₁
  have g : (p*a+b*c*d)^3+(p*b+a*c*d)^3+(p*c+a*b*d)^3+(p*d+a*b*c)^3 = 0 := by
    unfold vertexSum at h₂
    linear_combination h₂ + 3*p*a*b*c*d*h
  rcases cancel_cubes h g with h|h|h
  · left;linear_combination h
  · right;left;linear_combination h
  right;right;linear_combination h

theorem Pair.cube (q : Pair O A u (-u)) (ha : 5 ≤ A.card)
    (hh : 0 < h) (hr : A ⊆ roots h) (hp : code u ∈ roots h)
    (ht : Nat.Coprime 3 h) (hs : X ⊆ A) (hx : X.card = 4) :
    OnConic (insert (-u) (insert u X)) ↔ splitQuad X (code u) := by
  refine ⟨fun he => ?_,q.from_split ha hs hx⟩
  obtain ⟨a,b,c,d,hab,_,_,_,_,hcd,hX⟩ := card_eq_four.mp hx
  have hb := hs (show b ∈ X by rw [hX];simp)
  have hc := hs (show c ∈ X by rw [hX];simp)
  have hd := hs (show d ∈ X by rw [hX];simp)
  have ha' := hs (show a ∈ X by rw [hX];simp)
  have h₁ := (q.vertex_sum ha hs hx hX hab hcd).mp he
  have h₂ := vertex_power hh ht hp (hr ha') (hr hb) (hr hc) (hr hd) h₁
  rcases cancel_vertex h₁ h₂ with h|h|h
  · exact split_of_pair hX (q.axis_ne ha') (q.axis_ne hc) h₁ h
  · apply split_of_pair (a := a) (b := c) (c := b) (d := d) _ (q.axis_ne ha') (q.axis_ne hb) _ h
    · rw [hX,insert_comm b c]
    unfold vertexSum at *
    linear_combination h₁
  apply split_of_pair (a := a) (b := d) (c := b) (d := c) _ (q.axis_ne ha') (q.axis_ne hb) _ h
  · rw [hX];ext;simp;tauto
  unfold vertexSum at *
  linear_combination h₁

end Trace

end Directions
