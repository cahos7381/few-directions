module

public import Directions.Margin.Mantle27TorusOdd

/-!
# A simultaneous minus sign can occur at most eight times
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Frame

variable {A : Frame} {G : Probe} {S : Finset (ℂ × ℂ)} {h : ℕ}

theorem twin_eight (hr : A.r = 0) (hp : A.R = twin)
    (hv : G.Valid A.R.natDegree) (hu : G.U.eval 0 ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (hU : G.U = C z*twin)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (hg : ∀ p ∈ S, G.Holds A.r (-p.1) (-p.2)) :
    S.card ≤ 8 := by
  by_contra! hc
  have ht : (-1:ℂ) ≠ 0 := by norm_num
  have hprice : A.price = 8 := by rw [price,hp,twin_degree]
  have ha := linear (Probe.scale_valid _ hv hu ht ht) (twin_nonsplit hr hp) he hy
    (by omega) (fun p h => Probe.scale_iff.mpr (by simpa using hg p h))
  have := twin_sign hr hp (.inr rfl) ht hz hU ha
  norm_num at this

theorem two_sign_roots {x s : ℂ} (hh : 0 < h)
    (hs : Sign s) (hx : x^(2*h) = s) :
    x ∈ Directions.roots (2*(2*h)) := by
  rw [Directions.mem_roots (by omega),pow_mul,pow_right_comm,hx,sq_sign hs]

theorem twin_halves (hr : A.r = 0) (hp : A.R = twin)
    (hh : 0 < h) :
    ∃ G : Probe, G.Valid A.R.natDegree ∧
      (∀ x y s, Sign s → x^(2*h) = s → y^(2*h) = s → A.F.Holds x y →
        G.Holds A.r (s*x) (s*y)) ∧
      (∀ T : Finset (ℂ × ℂ), (∀ p ∈ T, A.F.Holds p.1 p.2) →
        (∀ p ∈ T, p.2 ≠ 0) → (∀ p ∈ T, G.Holds A.r (-p.1) (-p.2)) → T.card ≤ 8) := by
  have h₀ : A.R.eval 0 ≠ 0 := by rw [hp]; exact twin_zero_ne
  have hc : (2*h+1).Coprime (2*(2*h)) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_two_right,Nat.odd_iff]
      omega
    rw [Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  obtain ⟨f,hf,ht⟩ := transport (by omega) hc (base_zero h₀)
  let G := A.base.move f
  have hg : G.U.eval 0 ≠ 0 := by
    simp only [G,Probe.move,Probe.moved_zero,hf,ne_eq,one_ne_zero,not_false_eq_true]
  have hv : G.Valid A.R.natDegree := Probe.move_valid (base_valid h₀) (hf.trans_ne one_ne_zero)
  have hu : G.U = C (f A.F.d)*twin := by
    simp only [G,Probe.move,base,hp,moved_twin]
  have hz : f A.F.d ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_mul] at hu
    exact hv.hu hu
  refine ⟨G,hv,?_,fun _ he hy hg' => twin_eight hr hp hv hg hz hu he hy hg'⟩
  intro x y s hs hx hy he
  have hh' := Probe.move_holds (by omega) (two_sign_roots hh hs hx)
    (two_sign_roots hh hs hy) ht (base_iff.mpr he)
  rwa [pow_succ,pow_succ y,hx,hy] at hh'

end Frame

end Directions.Biquad
