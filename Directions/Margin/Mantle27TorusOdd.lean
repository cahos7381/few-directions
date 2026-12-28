module

public import Directions.Margin.Mantle27TorusOddTests

/-!
# Direct squaring transport for an odd order
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Frame

variable {A : Frame} {G : Probe} {S : Finset (ℂ × ℂ)} {u v : ℂ} {h : ℕ}

theorem twin_odd (hr : A.r = 0) (hp : A.R = twin)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (hh : 0 < h) (ho : Odd h) (hu : u ≠ 0) (hv : v ≠ 0)
    (sc : Scaled S Prod.fst Prod.snd h u v) :
    S.card ≤ if u = 1 then 12 else 16 := by
  have h₀ : A.R.eval 0 ≠ 0 := by rw [hp]; exact twin_zero_ne
  let B := A.base.scale A.r u⁻¹ v⁻¹
  have hb : B.U.eval 0 ≠ 0 := by
    unfold B
    rw [Probe.scaled_zero]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu))
      (pow_ne_zero _ (inv_ne_zero hv))) (base_zero h₀)
  have hvb : B.Valid A.R.natDegree := Probe.scale_valid _ (base_valid h₀) (base_zero h₀)
    (inv_ne_zero hu) (inv_ne_zero hv)
  obtain ⟨f,hf,ht⟩ := transport hh (Nat.coprime_two_left.mpr ho) hb
  let G := B.move f
  have hg : G.U.eval 0 ≠ 0 := by
    simp only [G,Probe.move,Probe.moved_zero,hf,ne_eq,one_ne_zero,not_false_eq_true]
  have hvg : G.Valid A.R.natDegree := Probe.move_valid hvb (hf.trans_ne one_ne_zero)
  have hvs := Probe.scale_valid A.r hvg hg (pow_ne_zero 2 hu) (pow_ne_zero 2 hv)
  have he' (p) (hs : p ∈ S) : (G.scale A.r (u^2) (v^2)).Holds A.r (p.1^2) (p.2^2) := by
    apply Probe.scale_iff.mpr
    rw [← mul_pow,← mul_pow]
    apply Probe.move_holds hh (sc p hs).1 (sc p hs).2 ht
    apply Probe.scale_iff.mpr
    rw [inv_mul_cancel_left₀ hu,inv_mul_cancel_left₀ hv]
    exact base_iff.mpr (he p hs)
  split
  · rename_i hu'
    have huB : G.U = C (f ((v⁻¹)^2*A.F.d))*twin := by
      simp only [G,Probe.move,B,Probe.scale,base,hr,hp,pow_zero,map_one,one_mul,
        comp_X,← mul_assoc,← map_mul,moved_twin,hu',inv_one]
    have hwB : G.W = C (f A.F.f)*twin := by
      simp only [G,Probe.move,B,Probe.scale,base,hr,hp,pow_zero,map_one,one_mul,
        comp_X,← mul_assoc,← map_mul,moved_twin,hu',inv_one]
    apply twin_square_twelve hvs hr hp _ _ he hy he'
    · rw [hp,hr,hu',one_pow]
      exact (twin_scale huB hwB _).1
    rw [hp,hr,hu',one_pow]
    exact (twin_scale huB hwB _).2
  exact twin_square_sixteen hvs hr hp he hy he'

end Frame

variable {S : Finset (ℂ × ℂ)} {h : ℕ} {d e f D u v : ℂ}

theorem torsion_twin_odd_scaled (hh : 0 < h) (ho : Odd h)
    (hu : u ≠ 0) (hv : v ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hs : Scaled S Prod.fst Prod.snd h u v)
    (hPQ : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ if u = 1 then 12 else 16 := by
  have hm : (-1:ℂ) ≠ 0 := by norm_num
  have hne : (2:ℂ) ≠ 0 ∨ e ≠ 0 := .inl (by norm_num)
  obtain ⟨A,hr,hp,_,_,_,heq⟩ := rectangle_data hm hm hd hf hD hne
  apply Frame.twin_odd hr hp (fun p hp => (heq _ _).mpr (hPQ p hp)) _ hh ho hu hv hs
  intro p hp
  exact right_ne_zero_of_mul (unit_ne (roots_unit hh (hs p hp).2))

theorem torsion_twin_odd_12 (hh : 0 < h) (ho : Odd h)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 12 := by
  have hs : Scaled S Prod.fst Prod.snd h 1 1 :=
    fun p hp => by simpa only [one_mul] using And.intro (hx p hp) (hy p hp)
  simpa using torsion_twin_odd_scaled hh ho one_ne_zero one_ne_zero hd hf hD hs hPQ

theorem torsion_scaled_odd (hh : 0 < h) (ho : Odd h)
    (hu : u ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, ((-u)*p.1^2+2*p.1+(-u⁻¹))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ if u = 1 then 12 else 16 := by
  let g (p : ℂ × ℂ) := (u*p.1,p.2)
  have hi : Function.Injective g := by
    intro p q h
    obtain ⟨hf',hs⟩ := Prod.mk.inj h
    exact Prod.ext (mul_left_cancel₀ hu hf') hs
  have hs : Scaled (S.image g) Prod.fst Prod.snd h u⁻¹ 1 := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simpa only [g,inv_mul_cancel_left₀ hu,one_mul] using And.intro (hx q hq) (hy q hq)
  rw [← card_image_of_injective S hi]
  suffices hc : (S.image g).card ≤ if u⁻¹ = 1 then 12 else 16 by
    simpa only [inv_eq_one] using hc
  apply torsion_twin_odd_scaled hh ho (inv_ne_zero hu) one_ne_zero hd hf hD hs (e:=e)
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  simp only [g]
  linear_combination u*hPQ q hq+(d*q.2^2+e*q.2+f)*(mul_inv_cancel₀ hu)

theorem torsion_scaled_odd_16 (hh : 0 < h) (ho : Odd h)
    (hu : u ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (hPQ : ∀ p ∈ S, ((-u)*p.1^2+2*p.1+(-u⁻¹))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 16 :=
  (torsion_scaled_odd hh ho hu hd hf hD hx hy hPQ).trans (by split <;> decide)

end Directions.Biquad
