/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowOrder

/-!
# A failed triangle-free endpoint inside the sampled directions

In one block of L physical directions all refined indices differ by
strictly less than M, where M bounds the number of refined columns in
the block. This strict inequality leaves room for a half-open interval.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.SpanCount

open Wiring Rank.Projection
variable {P : Finset ℂ} {B L M i : ℕ} {x y z p q : ℂ} {e : ℂ × ℂ}

def bad (P : Finset ℂ) (L : ℕ) :=
  (Rank.Projection.pairs P).filter fun e => e.1.re < e.2.re ∧
    ¬ Pair P ((tick P e.1 e.2 / L)*L) ((tick P e.1 e.2 / L)*L + L) e

namespace Bad

def interior (P : Finset ℂ) (M : ℕ) (e : ℂ × ℂ) :=
  (M:ℤ) ≤ index P e.1 e.2 ∧ index P e.1 e.2 + M < count P

def tag (P : Finset ℂ) (x : ℂ) := spot P (Rank.Projection.first P) x

theorem bounds (hm : slots P * L ≤ M) (hx : x ∈ P) (hy : y ∈ P)
    (h : Link P i (i+L) x y) :
    i * slots P ≤ moment P x y ∧ moment P x y < i * slots P + M := by
  have he : Event P (moment P x y) x y := ⟨hx,hy,h.1,rfl⟩
  have hs := he.small
  have hl := Nat.mul_le_mul_right (slots P) h.2.1
  have hr := Nat.mul_le_mul_right (slots P) (Nat.succ_le_of_lt h.2.2)
  rw [Nat.succ_mul,add_mul,mul_comm L] at hr
  unfold moment
  omega

theorem near (hm : slots P * L ≤ M) (hx : x ∈ P) (hy : y ∈ P)
    (hp : p ∈ P) (hq : q ∈ P) (h : Link P i (i+L) x y) (g : Link P i (i+L) p q) :
    |index P x y - index P p q| < (M:ℤ) := by
  have ha := bounds hm hx hy h
  have hb := bounds hm hp hq g
  rw [abs_lt]
  unfold index
  omega

theorem exchange (hc : Clean P) (hm : slots P * L ≤ M)
    (hl : e.1 ∈ P) (hr : e.2 ∈ P) (he : Link P i (i+L) e.1 e.2)
    (ha : interior P M e) (hx : x ∈ P) (hy : y ∈ P) (h : Link P i (i+L) x y) :
    Swap P (index P x y) (tag P x) (tag P y) := by
  have hn := abs_lt.mp (near hm hx hy hl hr h he)
  have hv : valid P (index P x y) := by unfold interior at ha; unfold valid; omega
  apply swap_of_edge hc hv (place_live hc _ hx) (place_live hc _ hy)
  rw [point_place hc hx,point_place hc hy]
  refine ⟨hx,hy,h.1,?_⟩
  rw [column_eq hv]
  have hh := hv.1
  unfold index at hh ⊢
  omega

theorem site (hc : Clean P) {j l r a b c : ℤ}
    (h : Swap P j a b) (hl : Swap P l a c) (hr : Swap P r b c)
    (h₁ : |l-j| ≤ (M:ℤ)) (h₂ : |r-j| ≤ (M:ℤ)) :
    ∃ d : ℤ, (j,d) ∈ triSites P M ∧
      (rank P j a = d ∨ rank P j a = d+1) := by
  have hg := (swap_positions hc h).2.2
  rcases (abs_eq (show (0:ℤ) ≤ 1 by decide)).mp hg with ht | ht
  · exact ⟨rank P j b,mem_filter.mpr ⟨touch_mem hc ⟨_,_,h.symm,rfl⟩,
      b,a,c,h.symm,rfl,by simp only; omega,r,l,h₂,h₁,hr,hl⟩,Or.inr (by omega)⟩
  exact ⟨rank P j a,mem_filter.mpr ⟨touch_mem hc ⟨_,_,h,rfl⟩,
    a,b,c,h,rfl,by simp only; omega,l,r,h₁,h₂,hl,hr⟩,Or.inl rfl⟩

def endpoint (P : Finset ℂ) (e : ℂ × ℂ) (v : ℤ × ℤ) (d : ℤ) :=
  rank P v.1 (tag P e.1) = v.2+d ∨ rank P v.1 (tag P e.2) = v.2+d

theorem witness (hc : Clean P) (hm : slots P * L ≤ M) (hl : 0 < L)
    (he : e ∈ bad P L) (ha : interior P M e) :
    ∃ v : ℤ × ℤ, ∃ d : ℤ, v ∈ triSites P M ∧ d ∈ Ico (0:ℤ) 2 ∧
      index P e.1 e.2 - v.1 ∈ Ico (-(M:ℤ)) M ∧ endpoint P e v d := by
  obtain ⟨he,ho,hn⟩ := mem_filter.mp he
  obtain ⟨h₁,h₂,_,_⟩ := (pair_iff hc).mp he
  let b := tick P e.1 e.2 / L
  let i := b*L
  have hc' : Wiring.Sectors.meeting P i (i+L) e.1 e.2 :=
    ⟨ho,Nat.div_mul_le_self _ _,by
      rw [show i+L = (b+1)*L by rw [Nat.succ_mul]]
      exact (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)⟩
  have hf : ∃ x ∈ P, (x = e.1 ∨ x = e.2) ∧ ¬ Clear P i (i+L) x := by
    by_cases h : Clear P i (i+L) e.1
    · exact ⟨e.2,h₂,Or.inr rfl,fun h' => hn ⟨h₁,h₂,hc',h,h'⟩⟩
    exact ⟨e.1,h₁,Or.inl rfl,h⟩
  obtain ⟨x,hx,hor,hf⟩ := hf
  unfold Clear at hf
  push Not at hf
  obtain ⟨y,hy,z,hz,hxy,hxz,hyz⟩ := hf
  have hstep {u v : ℂ} (hu : u ∈ P) (hv : v ∈ P) (h : Link P i (i+L) u v) :=
    exchange hc hm h₁ h₂ (link hc') ha hu hv h
  obtain ⟨a,hv,hk⟩ := site hc (hstep hx hy hxy) (hstep hx hz hxz) (hstep hy hz hyz)
    (near hm hx hz hx hy hxz hxy).le (near hm hy hz hx hy hyz hxy).le
  have hh := abs_lt.mp (near hm h₁ h₂ hx hy (link hc') hxy)
  have hd : ∃ d : ℤ, d ∈ Ico (0:ℤ) 2 ∧ rank P (index P x y) (tag P x) = a+d := by
    rcases hk with h|h
    · exact ⟨0,mem_Ico.mpr (by omega),by simpa using h⟩
    exact ⟨1,mem_Ico.mpr (by omega),h⟩
  obtain ⟨d,hd,hk⟩ := hd
  refine ⟨_,d,hv,hd,mem_Ico.mpr ⟨hh.1.le,hh.2⟩,?_⟩
  rcases hor with rfl|rfl
  · exact Or.inl hk
  exact Or.inr hk

end Bad
end Directions.BandGap.Lift.SpanCount
