module

public import Directions.Conic.WireSquare
public import Directions.Jamison

/-!
# Choosing the path length at the cube-root scale
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}


/-- A natural-number scale without any real powers. -/
theorem cube_root (hn : 1≤n) : ∃ r : ℕ, n≤r^3 ∧ r^3≤8*n := by
  have h : ∃ r : ℕ, n≤r^3 := ⟨n,by simpa using Nat.pow_le_pow_right hn (show 1≤3 by decide)⟩
  let r := Nat.find h
  have hr : n≤r^3 := Nat.find_spec h
  refine ⟨r,hr,?_⟩
  rcases le_or_gt r 1 with he|he
  · have hh := Nat.pow_le_pow_left he 3
    exact hh.trans (by norm_num;omega)
  have hl := Nat.find_min h (by omega : r-1<r)
  have hh := Nat.pow_le_pow_left (by omega : r≤2*(r-1)) 3
  rw [mul_pow] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (le_of_not_ge hl))

theorem fit_paths (hn : 10^38≤n) (hk : 10^34*(k+10)^3≤n^2) :
    ∃ r T : ℕ, 5000000≤r ∧ 10^6*r*(k+10)≤n ∧ 36*n≤T^2 ∧ 0<T ∧
      10^15*T≤r^2 ∧ n≤2*T*r ∧ T*r≤n := by
  obtain ⟨r,hl,hu⟩ := cube_root (by omega : 1≤10^15*n)
  have hr : 5000000≤r := Tenth.monotone_pow (by decide : (3:ℕ)≠0) (by omega)
  have hp : 0<r := by omega
  have h₀ : 10^6*r*(k+10)≤n := by
    apply Tenth.monotone_pow (by decide : (3:ℕ)≠0)
    rw [mul_pow,mul_pow]
    calc
      _ ≤ (10^6)^3*(8*(10^15*n))*(k+10)^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
      _ ≤ n*(10^34*(k+10)^3) := by
        rw [show (10^6)^3*(8*(10^15*n))*(k+10)^3=8*10^33*(n*(k+10)^3) by ring,
          show n*(10^34*(k+10)^3)=10^34*(n*(k+10)^3) by ring]
        exact Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ n*n^2 := Nat.mul_le_mul_left _ hk
      _ = _ := by ring
  have h₁ : 100*r^2≤n := by
    apply Tenth.monotone_pow (by decide : (3:ℕ)≠0)
    calc
      _ = 100^3*(r^3)^2 := by ring
      _ ≤ 100^3*(8*(10^15*n))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
      _ ≤ n^3 := by
        rw [show 100^3*(8*(10^15*n))^2=64*10^36*n^2 by ring,show n^3=n*n^2 by ring]
        exact Nat.mul_le_mul_right _ (by omega)
  let T := n/r
  have h₂ : 100*r≤T := (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_assoc,←sq])
  have ht : 0<T := by omega
  have h₃ : T*r≤n := Nat.div_mul_le_self ..
  have h₄ : n≤2*T*r := (Nat.lt_div_mul_add (a:=n) hp).le.trans
    (by change T*r+r≤_;rw [two_mul,add_mul];exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left _ ht))
  refine ⟨r,T,hr,h₀,?_,ht,?_,h₄,h₃⟩
  · linarith only [h₄,Nat.mul_le_mul_left T h₂,Nat.zero_le (T*r)]
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [mul_assoc,←pow_succ r 2]
  exact (Nat.mul_le_mul_left _ h₃).trans hl

theorem path_range (hg : General P) (hm : (lines P).card≤P.card+k)
    (hn : 10^38≤P.card) (hk : 10^34*(k+10)^3≤P.card^2) :
    ∃ F : PlaneMap, P.image F ⊆ Directions.roots (lines P).card := by
  obtain ⟨r,T,hr,hl,ht,ht',he,hn',hb⟩ := fit_paths hn hk
  obtain ⟨F,hF⟩ := shear_separates P
  have hp := card_image_of_injective P F.injective
  have hq := card_lines_affine F P
  have hd : (slopeSet (P.image F)).card≤(P.image F).card+k :=
    le_trans card_image_le (by rwa [←card_lines,hq,hp])
  have hu : Regular (P.image F) := ⟨hg.image_affine F,hF⟩
  have hs : 8*(lines P).card≤9*P.card := by nlinarith
  rw [←hp] at hl ht hn' hb
  obtain ⟨X,hx,ha⟩ := force_by_paths hu hd hr hl ht ht' he hn' hb
  obtain ⟨G,hi⟩ := polygon_of_major hu.gen (by omega) (by omega) hx.sub hx.conic ha.le
  rw [hq,image_image] at hi
  exact ⟨F.trans G,hi⟩

def tight (n k : ℕ) := 10^48*(k+10)^3≤n^2

theorem tight.split (h : tight n k) : near n k ∨ (10^38≤n ∧ 10^34*(k+10)^3≤n^2) := by
  unfold tight at h
  rcases le_or_gt (10^38) n with hn|hn
  · exact .inr ⟨hn,(Nat.mul_le_mul_right _ (by norm_num : (10:ℕ)^34≤10^48)).trans h⟩
  left
  unfold near
  apply Tenth.monotone_pow (by decide : (3:ℕ)≠0)
  calc
    _ = (10^48*(k+10)^3)^7 / 10^84 := by
      rw [show (10^48*(k+10)^3)^7 = (10^84*(k+10)^7)^3*10^84 by ring,
        Nat.mul_div_cancel _ (by positivity)]
    _ ≤ (n^2)^7 / 10^84 := Nat.div_le_div_right (Nat.pow_le_pow_left h 7)
    _ ≤ _ := by
      have h' : n^2 ≤ 10^84 := le_trans (Nat.pow_le_pow_left hn.le _) (by norm_num)
      have hh := Nat.mul_le_mul_left ((n^4)^3) h'
      rw [show (n^4)^3*n^2=(n^2)^7 by ring] at hh
      exact (Nat.div_le_div_right hh).trans_eq (Nat.mul_div_cancel _ (by positivity))

theorem tight.large (h : tight n k) : 1000*(k+10)≤n := by
  rcases h.split with he|⟨hn,hk⟩
  · exact he.large
  obtain ⟨_,_,hr,hl,-⟩ := fit_paths hn hk
  exact (Nat.mul_le_mul_right _ (by omega)).trans hl

end Wiring

end Directions
