/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfPrimePower

/-!
# Admissible ambient orders at the two largest possible maxima
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
  {p h k j : ℕ} {x y u z w : ℂ} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ} {F : Form}

theorem even_order (he : (-1:ℂ)^h=1) : 2∣h := by
  rcases Nat.even_or_odd h with hp|hp
  · exact even_iff_two_dvd.mp hp
  rw [hp.neg_one_pow] at he;norm_num at he

theorem normalized_order (hh : 0<h) (a : Sample T X Y h F) (hy : y≠0)
    (ho : ((1,1):ℂ × ℂ)∈T.image (fun i => (X i/x,Y i/y)))
    (hz : (u,z)∈T.image (fun i => (X i/x,Y i/y))) : z^h=1 := by
  obtain ⟨i,hi,he⟩ := mem_image.mp ho
  obtain ⟨j,hj,hg⟩ := mem_image.mp hz
  have hs := (div_eq_one_iff_eq hy).mp (Prod.mk.inj he).2
  rw [←(Prod.mk.inj hg).2,div_pow,←hs,(mem_roots hh).mp (a.hy _ hi),
    (mem_roots hh).mp (a.hy _ hj),div_one]

theorem Pentagonal.six_dvd (s : Pentagonal v T X Y F) (hh : 0<h) (a : Sample T X Y h F) :
    6∣h := by
  obtain ⟨x,y,w,u,b,d,_,hy,hw,hd,_,hu,_,_,hb,_,hg⟩ := s
  have h₁ : ((1,1):ℂ × ℂ)∈T.image (fun i => (X i/x,Y i/y)) := by rw [hg];simp [pentagon]
  have h₂ : (w*b)^h=1 := normalized_order (u:=(u^3)⁻¹) hh a hy h₁ (by rw [hg];simp [pentagon])
  have h₃ : (-(w/b))^h=1 := normalized_order (u:=u) hh a hy h₁ (by rw [hg];simp [pentagon])
  have hb' : b≠0 := by
    have h : u≠0 := unit_ne (roots_unit hd hu)
    rcases hb with e|e <;> simpa [e] using h
  have he : (-(w^2))^h=1 := by
    rw [show -(w^2)=w*b*(-(w/b)) by field_simp,mul_pow,h₂,h₃,one_mul]
  have hp : w^h=1 := by
    rw [←show (-(w^2))^2=w by rw [neg_sq,←pow_mul,show (2:ℕ)*2=3+1 by decide,pow_succ,
      hw.pow_eq_one,one_mul],←pow_mul,mul_comm,pow_mul,he,one_pow]
  have h₄ : 2∣h := even_order (by
    rw [show (-1:ℂ)=(-(w^2))^3 by
      rw [show (-(w^2))^3= -((w^3)^2) by ring,hw.pow_eq_one];norm_num,←pow_mul,mul_comm,pow_mul,he,one_pow])
  exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h₄ (hw.dvd_of_pow_eq_one _ hp)

theorem five_iff (hp : p.Prime) (hv : v (p:ℂ)<1) (hp' : 3<p) (hh : 0<h) :
    Realizes v h 5 ↔ 6*p∣h := by
  constructor
  · rintro ⟨P,F,hc,a,e⟩
    have hs := (e.pentagonal hh a hc).six_dvd hh a
    have ht := e.order_dvd hp hv hh a (by omega)
    have hm : Nat.Coprime 6 p := by
      rw [show 6=2*3 by decide]
      exact Nat.Coprime.mul_left
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp')).symm
    exact hm.mul_dvd_of_dvd_of_dvd hs ht
  exact (five_prime hp hv hp').widen (by positivity) hh

theorem Dyad.Pattern.twelve_dvd {P : Finset (ℂ × ℂ)} (hp : Dyad.Pattern P)
    (hh : 0<h) (a : Sample T X Y h F) (hy : y≠0)
    (hg : T.image (fun i => (X i/x,Y i/y))=P) : 12∣h := by
  obtain ⟨k,b,d,r,s,t,w,g,hw,_,rfl⟩ := hp
  have h₁ : ((1,1):ℂ × ℂ)∈T.image (fun i => (X i/x,Y i/y)) := by rw [hg];simp [panel]
  have h₂ : (s*t)^h=1 := normalized_order (u:=d*r) hh a hy h₁ (by rw [hg];simp [panel])
  have h₃ : (w*t)^h=1 := normalized_order (u:=b*r) hh a hy h₁ (by rw [hg];simp [panel])
  have h₄ : (s*t)^(2*2^k)= -1 := by rw [mul_pow,g.slope,g.low,mul_one]
  have h₅ : 3∣h := by
    have hn := hw.dvd_of_pow_eq_one _ (show w^(h*2^(k+1))=1 by
      have := congrArg (· ^ (2*2^k)) h₃
      rw [←pow_mul,mul_comm h,mul_pow,pow_mul t,g.low,one_pow,mul_one,one_pow] at this
      rwa [pow_succ',mul_comm])
    exact ((show Nat.Coprime 3 2 by decide).pow_right _).dvd_of_dvd_mul_right hn
  have h₆ : 4∣h := by
    have he : 2∣h := even_order (by rw [←h₄,←pow_mul,mul_comm _ h,pow_mul,h₂,one_pow])
    obtain ⟨m,rfl⟩ := he
    have hm : 2∣m := even_order (by
      rw [←h₄,←pow_mul,mul_assoc,mul_comm (2^k),←mul_assoc,pow_mul,h₂,one_pow])
    exact Nat.mul_dvd_mul_left 2 hm
  exact (show Nat.Coprime 3 4 by decide).mul_dvd_of_dvd_of_dvd h₅ h₆

theorem dyadic_iff (hv : v 2<1) (hh : 0<h) : Realizes v h 4 ↔ 12∣h := by
  constructor
  · rintro ⟨P,F,hc,a,e⟩
    obtain ⟨i,hi,hp⟩ := Dyad.classify hv hh a e hc
    exact hp.twelve_dvd hh a (unit_ne (roots_unit hh (a.hy _ hi))) rfl
  have hw := Complex.isPrimitiveRoot_exp 3 (by decide)
  obtain ⟨ht,he,F,ha⟩ := Dyad.example_four hv hw
  have h₀ : Realizes v 12 4 := ⟨_,F,ht,ha,he⟩
  exact h₀.widen (by decide) hh

end Residue
end HalfFan

end Directions.BandGap.Lift
