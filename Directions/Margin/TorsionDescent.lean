module

public import Directions.Margin.TorsionTransport

/-!
# A sign descent on pairs of roots of unity

We use the sign and squaring alternatives in the spirit of Beukers–Smyth,
Cyclotomic points on curves. A fixed deletion of points meeting a sign
translate avoids paying for any exceptional set at each halving of the order.
The scales used for the two coordinates may be different.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion

variable {ι : Type*} {T : Finset ι} {x y : ι → ℂ} {h m e b : ℕ}
  {R G : ℂ → ℂ → Prop} {u v : ℂ}

def Sign (s : ℂ) := s = 1 ∨ s = -1

theorem Sign.ne {s : ℂ} (hs : Sign s) : s ≠ 0 := by
  rcases hs with rfl|rfl <;> norm_num

theorem Sign.rel {s t : ℂ} (hs : Sign s) (ht : Sign t) :
    ∃ r, Sign r ∧ t = s*r := by
  rcases hs with rfl|rfl
  · exact ⟨t,ht,(one_mul t).symm⟩
  exact ⟨-t,by rcases ht with rfl|rfl <;> simp [Sign],by simp⟩

theorem larger (f : ι → ℂ) (hs : ∀ i ∈ T, Sign (f i)) :
    ∃ s : ℂ, Sign s ∧ ∃ S ⊆ T, T.card ≤ 2*S.card ∧ ∀ i ∈ S, f i = s := by
  classical
  have hc := card_filter_add_card_filter_not (s := T) (fun i => f i = 1)
  by_cases he : T.card ≤ 2*(T.filter (fun i => f i = 1)).card
  · exact ⟨1,Or.inl rfl,_,filter_subset ..,he,fun _ hx => (mem_filter.mp hx).2⟩
  exact ⟨-1,Or.inr rfl,T.filter (fun i => ¬f i = 1),filter_subset ..,by omega,
    fun i hi => (hs i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2⟩

def Scaled (T : Finset ι) (x y : ι → ℂ) (h : ℕ) (u v : ℂ) : Prop :=
  ∀ i ∈ T, u*x i ∈ roots h ∧ v*y i ∈ roots h

theorem Scaled.part (hm : 0 < m) (a : Scaled T x y (2*m) u v) :
    ∃ s t : ℂ, Sign s ∧ Sign t ∧ ∃ S ⊆ T,
      T.card ≤ 4*S.card ∧ ∀ i ∈ S, (u*x i)^m = s ∧ (v*y i)^m = t := by
  obtain ⟨s,hs,S,hS,h₁,f⟩ := larger (T := T) (fun i => (u*x i)^m)
    (fun i hi => Polar.half_sign hm (a i hi).1)
  obtain ⟨t,ht,U,hU,h₂,g⟩ := larger (T := S) (fun i => (v*y i)^m)
    (fun i hi => Polar.half_sign hm (a i (hS hi)).2)
  exact ⟨s,t,hs,ht,U,hU.trans hS,by omega,fun i hi => ⟨f i (hU hi),g i hi⟩⟩

structure Test (T : Finset ι) (x y : ι → ℂ) (R G : ℂ → ℂ → Prop) (b : ℕ) : Prop where
  linear : ∀ a d : ℂ, a ≠ 0 → d ≠ 0 → ∀ S ⊆ T, b < S.card →
    (∀ i ∈ S, G (a*x i) (d*y i)) → ∀ X Y, G (a*X) (d*Y) → R X Y
  square : ∀ a d : ℂ, a ≠ 0 → d ≠ 0 → ∀ S ⊆ T,
    (∀ i ∈ S, G (a*x i^2) (d*y i^2)) → S.card ≤ b

def Moves (T : Finset ι) (x y : ι → ℂ) (R : ℂ → ℂ → Prop) (b : ℕ) : Prop :=
  ∀ {h e : ℕ} {u v : ℂ}, 0 < h → e.Coprime h → u ≠ 0 → v ≠ 0 → Scaled T x y h u v →
  ∃ G, Test T x y R G b ∧ ∀ i ∈ T, G ((u*x i)^e) ((v*y i)^e)

def Free (T : Finset ι) (x y : ι → ℂ) (R : ℂ → ℂ → Prop) : Prop :=
  ∀ i ∈ T, ∀ s t, Sign s → Sign t → R (s*x i) (t*y i) → s = 1 ∧ t = 1

theorem halve (hm : 0 < m) (he : Even m) (a : Scaled T x y (2*m) u v)
    (hu : u ≠ 0) (hv : v ≠ 0) (g : Moves T x y R b) (f : Free T x y R)
    (hc : 4*b < T.card) : ∃ u' v' : ℂ, u' ≠ 0 ∧ v' ≠ 0 ∧ Scaled T x y m u' v' := by
  have hcop : (m+1).Coprime (2*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_two_right,Nat.odd_iff]
      rw [Nat.even_iff] at he
      omega
    rw [Nat.coprime_self_add_left];exact Nat.coprime_one_left _
  obtain ⟨G,hG,h⟩ := g (by omega) hcop hu hv a
  obtain ⟨s,t,hs,ht,S,hS,hb,hst⟩ := a.part hm
  have hr := hG.linear (s*u) (t*v) (mul_ne_zero hs.ne hu) (mul_ne_zero ht.ne hv) S hS
    (by omega) (fun i hi => by
      simpa only [pow_succ,(hst i hi).1,(hst i hi).2,mul_assoc] using h i (hS hi))
  have full (i) (hi : i ∈ T) : (u*x i)^m = s ∧ (v*y i)^m = t := by
    obtain ⟨r,hr',er⟩ := hs.rel (Polar.half_sign hm (a i hi).1)
    obtain ⟨w,hw,ew⟩ := ht.rel (Polar.half_sign hm (a i hi).2)
    have hf := f i hi r w hr' hw (hr _ _ (by
      simpa only [pow_succ,er,ew,mul_assoc,mul_left_comm,mul_comm] using h i hi))
    rw [er,ew,hf.1,hf.2,mul_one,mul_one];exact ⟨rfl,rfl⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  have hx := unit_ne (roots_unit (by omega) (a i hi).1)
  have hy := unit_ne (roots_unit (by omega) (a i hi).2)
  refine ⟨(u*x i)⁻¹*u,(v*y i)⁻¹*v,mul_ne_zero (inv_ne_zero hx) hu,
    mul_ne_zero (inv_ne_zero hy) hv,?_⟩
  intro j hj
  rw [mem_roots hm,mem_roots hm,mul_assoc,mul_assoc,mul_pow (u*x i)⁻¹,mul_pow (v*y i)⁻¹,inv_pow,inv_pow,
    (full j hj).1,(full j hj).2,(full i hi).1,(full i hi).2,
    inv_mul_cancel₀ hs.ne,inv_mul_cancel₀ ht.ne]
  exact ⟨rfl,rfl⟩

theorem Moves.bound (g : Moves T x y R b) (f : Free T x y R)
    (hh : 0 < h) (hu : u ≠ 0) (hv : v ≠ 0) (a : Scaled T x y h u v) :
    T.card ≤ 4*b := by
  induction h using Nat.strong_induction_on generalizing u v with
  | ind h ih =>
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with hm|hm
      · by_contra! hc
        obtain ⟨u',v',hu',hv',ha⟩ := halve (by omega) hm a hu hv g f hc
        exact hc.not_ge (ih m (by omega) (by omega) hu' hv' ha)
      have hcop : (m+2).Coprime (2*m) := by
        apply Nat.Coprime.mul_right
        · rw [Nat.coprime_add_self_left,Nat.coprime_two_right];exact hm
        rw [Nat.coprime_self_add_left,Nat.coprime_two_left];exact hm
      obtain ⟨G,hG,h⟩ := g hh hcop hu hv a
      obtain ⟨s,t,hs,ht,S,hS,hb,hst⟩ := a.part (by omega)
      have := hG.square (s*u^2) (t*v^2) (mul_ne_zero hs.ne (pow_ne_zero _ hu))
        (mul_ne_zero ht.ne (pow_ne_zero _ hv)) S hS (fun i hi => by
          simpa only [pow_add,(hst i hi).1,(hst i hi).2,mul_pow,mul_assoc] using h i (hS hi))
      omega
    obtain ⟨G,hG,h⟩ := g hh (Nat.coprime_two_left.mpr he) hu hv a
    have := hG.square (u^2) (v^2) (pow_ne_zero _ hu)
      (pow_ne_zero _ hv) T (Subset.refl _) (fun i hi => by
        simpa only [mul_pow] using h i hi)
    omega

/-- An arbitrary finite set of pairs of vertices on independently
rotated regular polygons. Passing to a common multiple costs nothing. -/
structure Arcs (T : Finset ι) (x y : ι → ℂ) (h : ℕ) : Prop where
  left : ∀ i ∈ T, ‖x i‖ = 1
  right : ∀ i ∈ T, ‖y i‖ = 1
  scales : ∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧ Scaled T x y h u v

theorem Arcs.sub {S : Finset ι} (a : Arcs T x y h) (hs : S ⊆ T) : Arcs S x y h := by
  obtain ⟨u,v,hu,hv,s⟩ := a.scales
  exact ⟨fun i hi => a.left i (hs hi),fun i hi => a.right i (hs hi),
    u,v,hu,hv,fun i hi => s i (hs hi)⟩

theorem Arcs.of_roots (hh : 0 < h)
    (hx : ∀ i ∈ T, x i ∈ roots h) (hy : ∀ i ∈ T, y i ∈ roots h) : Arcs T x y h := by
  refine ⟨fun i hi => roots_unit hh (hx i hi),fun i hi => roots_unit hh (hy i hi),
    1,1,one_ne_zero,one_ne_zero,?_⟩
  intro i hi
  simpa only [one_mul] using And.intro (hx i hi) (hy i hi)

end Torsion

end Directions
