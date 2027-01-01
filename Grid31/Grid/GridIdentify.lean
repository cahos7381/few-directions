/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridRealShape

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! Rigidity on the whole real curve. Both placements retain the three
parameters 3, −2, 4, sufficient to identify the oriented parabola. -/

variable {N : ℕ} {S : Points} {F : Form ℤ} {G : Form ℝ}

theorem Axis.completed {b : Bool} (h : Axis F b) :
    ∃ A B C D : ℝ, A ≠ 0 ∧ ∀ x y : ℝ,
      F.real.val x y = A*(pick b x y)^2+B*pick b x y+C*pick b y x+D := by
  cases b
  · change F.c = 0 ∧ F.b = 0 ∧ F.a ≠ 0 at h
    refine ⟨F.a,F.d,F.e,F.f,by exact_mod_cast h.2.2,?_⟩
    intro x y
    simp [Form.real,Form.val,pick,h.1,h.2.1]
  · change F.a = 0 ∧ F.b = 0 ∧ F.c ≠ 0 at h
    refine ⟨F.c,F.e,F.d,F.f,by exact_mod_cast h.2.2,?_⟩
    intro x y
    simp [Form.real,Form.val,pick,h.1,h.2.1]
    ring

namespace Shape

variable {p : Shape N}

theorem expanded (h : Axis F p.swap) :
    ∃ A B C D : ℝ, A ≠ 0 ∧ ∀ x y : ℝ,
      F.real.val x y = A*(p.X x y)^2+B*p.X x y+C*p.Y x y+D := by
  obtain ⟨A,B,C,D,hA,he⟩ := h.completed
  let u := reflection N p.rx p.x0
  let v := reflection N p.ry p.y0
  refine ⟨A,direction p.rx*(2*A*u+B),direction p.ry*C,A*u^2+B*u+C*v+D,hA,?_⟩
  intro x y
  have h₁ : pick p.swap x y = direction p.rx*p.X x y+u := reflection_inv ..
  have h₂ : pick p.swap y x = direction p.ry*p.Y x y+v := reflection_inv ..
  rw [he,h₁,h₂]
  cases p.rx <;> cases p.ry <;> simp [direction] <;> ring

theorem samples (p : Shape N) (hn : 1000 ≤ N) :
    3 ∈ parameters N p.y0 ∧ -2 ∈ parameters N p.y0 ∧ 4 ∈ parameters N p.y0 := by
  have hi : p.first ≤ 1 := by have := p.place;unfold Placement at this;omega
  have hh := count_ge hn
  have h₁ : 1 ∈ block N p.y0 := p.place.initial.mpr (by omega)
  have h₂ : 2 ∈ block N p.y0 := p.place.initial.mpr (by omega)
  exact ⟨mem_image.mpr ⟨(1,true),mem_product.mpr ⟨h₁,mem_univ _⟩,by decide⟩,
    mem_image.mpr ⟨(1,false),mem_product.mpr ⟨h₁,mem_univ _⟩,by decide⟩,
    mem_image.mpr ⟨(2,true),mem_product.mpr ⟨h₂,mem_univ _⟩,by decide⟩⟩

theorem value {A B C D : ℝ}
    (hw : p.Witness S) (hg : OnReal G S)
    (he : ∀ x y : ℝ, G.val x y = A*(p.X x y)^2+B*p.X x y+C*p.Y x y+D)
    (s d : ℤ) (hs : s ∈ parameters N p.y0) (hd : height s = 6*d) :
    A*((p.K:ℝ)*s)^2 + B*((p.K:ℝ)*s) + C*d + D = 0 := by
  obtain ⟨i,hi,hx,hy⟩ := hw s hs
  have hx' : p.X i.1 i.2 = (p.K:ℝ)*s := by
    rw [p.X_cast,hx]
    push_cast
    ring
  have hy' : p.Y i.1 i.2 = (d:ℝ) := by
    rw [p.Y_cast,show p.y i-p.y0 = d by omega]
  have hh := hg i hi
  rwa [he,hx',hy'] at hh

theorem identified {A B C D K : ℝ} (hk : K ≠ 0)
    (u : A*(K*3)^2 + B*(K*3) + C*1 + D = 0)
    (v : A*(K*(-2))^2 + B*(K*(-2)) + C*1 + D = 0)
    (w : A*(K*4)^2 + B*(K*4) + C*2 + D = 0) :
    B = -A*K ∧ C = -6*A*K^2 ∧ D = 0 := by
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ hk
    linarith only [u,v]
  · linarith only [u,v,w]
  · linarith only [u,v,w]

theorem matches_of_witness (h : Axis F p.swap) (hw : p.Witness S) (hf : Lies F S)
    (hn : 1000 ≤ N) : p.Matches F.real := by
  obtain ⟨A,B,C,D,hA,he⟩ := expanded (p:=p) h
  obtain ⟨hs,ht,hu⟩ := p.samples hn
  have hi := value hw (Form.real_on hf) he 3 1 hs (by decide)
  have hj := value hw (Form.real_on hf) he (-2) 1 ht (by decide)
  have hk := value hw (Form.real_on hf) he 4 2 hu (by decide)
  push_cast at hi hj hk
  obtain ⟨hB,hC,hD⟩ := identified (show (p.K:ℝ) ≠ 0 by exact_mod_cast p.pos.ne') hi hj hk
  refine ⟨A,hA,?_⟩
  intro x y
  rw [he,hB,hC,hD,eqn]
  ring

theorem Matches.scale {H : Form ℝ} (h : p.Matches G)
    {c : ℝ} (hc : c ≠ 0) (he : ∀ x y : ℝ, H.val x y = c*G.val x y) : p.Matches H := by
  obtain ⟨a,ha,hh⟩ := h
  exact ⟨c*a,mul_ne_zero hc ha,fun x y => by rw [he,hh,mul_assoc]⟩

end Shape

end Directions.Grid
