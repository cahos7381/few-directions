module

public import Directions.NearMinimum.TraceFive

/-!
# The pencil through four circle points and an off-circle point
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

def power (u : ℂ) := ‖u‖^2-1

def ratio (u v : ℂ) (s : ℂ × ℂ) := turn s.1 s.2 u / turn s.1 s.2 v

theorem power_ne (hu : ‖u‖ ≠ 1) : power u ≠ 0 := by
  intro h
  unfold power at h
  apply hu
  nlinarith only [h,norm_nonneg u]

theorem power_eval (x : ℂ) : eval x ![1,0,1,0,0,-1] = power x := by
  change quadValue 1 0 1 0 0 (-1) x = _
  rw [power,Complex.sq_norm,Complex.normSq_apply,quadValue];ring

theorem pencil (u a b c d : ℂ) :
    ∃ q : Coeff, ∀ z, eval z q =
      turn a b z*turn c d z*power u - turn a b u*turn c d u*power z := by
  obtain ⟨f,hf⟩ := two_lines a b c d
  refine ⟨power u • f - (turn a b u*turn c d u) • ![1,0,1,0,0,-1],?_⟩
  intro z
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hf,power_eval];ring

/-- Both additional points can be inside or outside the unit disc. -/
structure Pair (O A : Finset ℂ) (u v : ℂ) : Prop where
  gen : General O
  sub : A ⊆ O
  unit : ∀ x ∈ A, ‖x‖ = 1
  left : u ∈ O
  right : v ∈ O
  diff : u ≠ v
  first : ‖u‖ ≠ 1
  second : ‖v‖ ≠ 1

namespace Pair

variable (p : Pair O A u v)
include p

theorem ul (hx : x ∈ A) : x ≠ u := fun e => p.first (e ▸ p.unit x hx)

theorem vr (hx : x ∈ A) : x ≠ v := fun e => p.second (e ▸ p.unit x hx)

theorem good (hs : s ∈ A.offDiag) : turn s.1 s.2 u ≠ 0 ∧ turn s.1 s.2 v ≠ 0 := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hs
  exact ⟨p.gen.turn_ne (p.sub hx) (p.sub hy) p.left hne (p.ul hx) (p.ul hy),
    p.gen.turn_ne (p.sub hx) (p.sub hy) p.right hne (p.vr hx) (p.vr hy)⟩

theorem pos (hs : s ∈ A.offDiag) : ratio u v s ≠ 0 :=
  div_ne_zero (p.good hs).1 (p.good hs).2

theorem condition (hs : s ∈ A.offDiag) (ht : t ∈ A.offDiag)
    (hX : X = {s.1,s.2,t.1,t.2}) (h₄ : X.card = 4)
    (he : OnConic (insert v (insert u X))) :
    ratio u v s * ratio u v t = power u / power v := by
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hs
  obtain ⟨hc,hd,_⟩ := mem_offDiag.mp ht
  have hx : X ⊆ A := by
    rw [hX]
    exact insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
  have hu : u ∉ X := fun h => p.ul (hx h) rfl
  have hi : insert u X ⊆ O := insert_subset p.left (hx.trans p.sub)
  obtain ⟨q,hq⟩ := pencil u s.1 s.2 t.1 t.2
  have h (z) (hz : z ∈ insert u X) : eval z q = 0 := by
    rw [hq]
    rcases mem_insert.mp hz with rfl|hz
    · ring
    rw [show power z = 0 by rw [power,p.unit _ (hx hz)];norm_num]
    rw [hX] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp [turn,det,mul_comm]
  have hv := Corners.unique (p.gen.mono hi) (by rw [card_insert_of_notMem hu,h₄]) h he
  rw [hq] at hv
  rw [ratio,ratio,div_mul_div_comm,div_eq_div_iff (mul_ne_zero (p.good hs).2 (p.good ht).2)
    (power_ne p.second)]
  linarith only [hv]

end Pair


namespace Pair

variable (p : Pair O A u v)
include p

theorem sufficient (ha : 5 ≤ A.card) (hs : s ∈ A.offDiag) (ht : t ∈ A.offDiag)
    (hX : X = {s.1,s.2,t.1,t.2}) (h₄ : X.card = 4)
    (hr : ratio u v s * ratio u v t = power u / power v) :
    OnConic (insert v (insert u X)) := by
  obtain ⟨ha',hb,h₁⟩ := mem_offDiag.mp hs
  obtain ⟨hc,hd,h₂⟩ := mem_offDiag.mp ht
  have hx : X ⊆ A := by
    rw [hX]
    exact insert_subset ha' (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
  obtain ⟨q,hq⟩ := pencil u s.1 s.2 t.1 t.2
  refine on_conic.mpr ⟨q,?_,?_⟩
  · obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card (show X.card < A.card by omega)
    rw [hX] at hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    have h₃ := p.gen.turn_ne (p.sub ha') (p.sub hb) (p.sub hz) h₁ (Ne.symm hn.1) (Ne.symm hn.2.1)
    have h₄ := p.gen.turn_ne (p.sub hc) (p.sub hd) (p.sub hz) h₂ (Ne.symm hn.2.2.1) (Ne.symm hn.2.2.2)
    intro h
    have hv := hq z
    rw [h,map_zero,show power z = 0 by rw [power,p.unit _ hz];norm_num,mul_zero,sub_zero] at hv
    exact mul_ne_zero (mul_ne_zero h₃ h₄) (power_ne p.first) hv.symm
  intro z hz
  rw [hq]
  rcases mem_insert.mp hz with rfl|hz
  · rw [ratio,ratio,div_mul_div_comm,div_eq_div_iff (mul_ne_zero (p.good hs).2 (p.good ht).2)
      (power_ne p.second)] at hr
    linarith only [hr]
  rcases mem_insert.mp hz with rfl|hz
  · ring
  rw [show power z = 0 by rw [power,p.unit _ (hx hz)];norm_num]
  rw [hX] at hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl <;> simp [turn,det,mul_comm]

end Pair

end Trace

end Directions
