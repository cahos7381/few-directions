/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfStretch

/-!
# The five possible types of chords and their compatible valuation levels
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Chord

open scoped ComplexConjugate
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  {h : ℕ} {p g : ℂ}

/-- The letters A and D stand for the two pure types. B joins the two
layers and contributes twice. C and E each contribute just one endpoint. -/
theorem table {A B C D E : ℕ} {u x y z t w : Γ}
    (ha : A≤14) (hb : B≤12) (hc : C≤12) (hd : D≤14) (he : E≤12)
    (ht : 1<t) (hw : t<w) (hxy : x<y) (hyz : y<z)
    (h₁ : x≤1 ↔ y≤t) (h₂ : x≤1 ↔ z≤w)
    (a : Balance A 1 u x) (b : Budget B t u y) (c : Budget C w u z)
    (d : Balance D t u z) (e : Budget E t u x) :
    A+2*B+C+D+E ≤36 := by
  have htw := ht.trans hw
  have hxz := hxy.trans hyz
  by_cases hB : 6<B
  · obtain ⟨h,h'⟩ := b.many hB
    have hA : A=0 := by
      by_contra! hA
      rcases a (by omega) with k|k
      · exact (ht.trans_le h).not_ge k.1
      exact hxy.ne (k.symm.trans h')
    have hD : D=0 := by
      by_contra! hD
      rcases d (by omega) with k|k
      · exact ((h.trans_eq h').trans_lt hyz).not_ge k.2
      exact hyz.ne (h'.symm.trans k)
    have hC : C≤6 := by
      by_contra! hC
      exact hyz.ne (h'.symm.trans (c.many hC).2)
    have hE : E≤6 := by
      by_contra! hE
      exact hxy.ne ((e.many hE).2.symm.trans h')
    omega
  by_cases hA : 0<A
  · rcases a hA with ⟨hu,hx⟩|hu
    · have hE : E=0 := by
        by_contra! hE
        exact (e.active (by omega)).elim (hu.trans_lt ht).not_ge (hx.trans_lt ht).not_ge
      have hC : C≤6 := by
        by_contra! hC
        exact (hu.trans_lt htw).not_ge (c.many hC).1
      by_cases hD : 0<D
      · have hz : z≤t := (d hD).elim And.right (fun h => h ▸ hu.trans ht.le)
        have hB' : B=0 := by
          by_contra! hn
          exact (b.active (by omega)).elim (hu.trans_lt ht).not_ge (hyz.trans_le hz).not_ge
        omega
      omega
    by_cases hx : x≤1
    · have hE : E=0 := by
        by_contra! hE
        exact (e.active (by omega)).elim ((hu.trans_le hx).trans_lt ht).not_ge (hx.trans_lt ht).not_ge
      have hC : C≤6 := by
        by_contra! hC
        exact hxz.ne (hu.symm.trans (c.many hC).2)
      by_cases hD : 0<D
      · have hz : z≤t := (d hD).elim And.right (fun h => h ▸ (hu.trans_le hx).trans ht.le)
        have hB' : B=0 := by
          by_contra! hn
          exact (b.active (by omega)).elim ((hu.trans_le hx).trans_lt ht).not_ge (hyz.trans_le hz).not_ge
        omega
      omega
    have hB' : B=0 := by
      by_contra! hn
      exact (b.balance (by omega)).elim (fun h => hx (h₁.mpr h.2)) (fun h => hxy.ne (hu.symm.trans h))
    have hC : C=0 := by
      by_contra! hn
      exact (c.balance (by omega)).elim (fun h => hx (h₂.mpr h.2)) (fun h => hxz.ne (hu.symm.trans h))
    have hD : D=0 := by
      by_contra! hn
      exact (d (by omega)).elim (fun h => hx (h₂.mpr (h.2.trans hw.le))) (fun h => hxz.ne (hu.symm.trans h))
    omega
  by_cases hD : 0<D
  · by_cases hz : z≤t
    · have hu : u≤t := (d hD).elim And.left (fun h => h.trans_le hz)
      have hC : C=0 := by
        by_contra! hn
        exact (c.active (by omega)).elim (hu.trans_lt hw).not_ge (hz.trans_lt hw).not_ge
      have hE : E≤6 := by
        by_contra! hE
        have hh := e.many hE
        exact (hxz.trans_le hz).not_ge (hh.1.trans_eq hh.2)
      omega
    have hu : u=z := (d hD).resolve_left (fun h => hz h.2)
    have hB' : B=0 := by
      by_contra! hn
      exact (b.balance (by omega)).elim (fun h => hz (hu.symm.trans_le h.1))
        (fun h => hyz.ne (h.symm.trans hu))
    have hE : E=0 := by
      by_contra! hn
      exact (e.balance (by omega)).elim (fun h => hz (hu.symm.trans_le h.1))
        (fun h => hxz.ne (h.symm.trans hu))
    omega
  omega

theorem Row.fourteen {a b : ℂ} (d : Row h p a b) : (band h p a b).card≤14 :=
  Fu.fourteen d.chart d.pos

theorem bound (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1) (hg : ‖g‖=1) (hf : Free g) :
    (band h p 1 1).card+2*(band h p 1 g).card+(band h p 1 (g^2)).card+
      (band h p g g).card+(band h p g⁻¹ g).card ≤36 := by
  have a : Row h p 1 1 := ⟨hh,hp,ho,norm_one,norm_one⟩
  have b : Row h p 1 g := ⟨hh,hp,ho,norm_one,hg⟩
  have c : Row h p 1 (g^2) := ⟨hh,hp,ho,norm_one,by rw [norm_pow,hg,one_pow]⟩
  have d : Row h p g g := ⟨hh,hp,ho,hg,hg⟩
  have e : Row h p g⁻¹ g := ⟨hh,hp,ho,by rw [norm_inv,hg,inv_one],hg⟩
  have h₁ : Free (g/1) := by rw [div_one];exact hf
  have h₂ : Free (g^2/1) := by
    rw [div_one];intro k hk;rw [←pow_mul];exact hf _ (by omega)
  have h₃ : Free (g/g⁻¹) := by rw [div_inv_eq_mul,←pow_two];rwa [div_one] at h₂
  by_cases hi : IsIntegral ℤ g
  · have hb := b.two h₁ (by rwa [div_one])
    have hc := c.two h₂ (by rw [div_one];exact hi.pow _)
    have he := e.two h₃ (by rw [div_inv_eq_mul];exact hi.mul hi)
    have := a.fourteen
    have := d.fourteen
    omega
  obtain ⟨V,hv⟩ := finite_place hi
  let v := V.valuation
  have ht : 1<v g := hv
  have ht' : 0<v g := zero_lt_one.trans ht
  have hs : v g<v g^2 := by
    rw [sq]
    exact (one_mul (v g)).symm.trans_lt (mul_lt_mul_of_pos_right ht ht')
  have hx : 0<v (conj p) := pos_iff_ne_zero.mpr (by simpa using hp)
  have hxy : v (conj p)<v (conj p)*v g :=
    (mul_one (v (conj p))).symm.trans_lt (mul_lt_mul_of_pos_left ht hx)
  have hyz := mul_lt_mul_of_pos_left hs hx
  have ha := a.balance v le_rfl
  have hb := b.budget v (by rwa [map_one])
  have hc := c.budget v (by rw [map_one,map_pow];exact ht.trans hs)
  have hd := d.balance v le_rfl
  have he := e.budget v (by rw [map_inv₀];exact (inv_lt_one_of_one_lt₀ ht).trans ht)
  rw [map_one,mul_one,mul_one] at ha
  rw [map_one,mul_one] at hb
  rw [map_one,mul_one,map_pow] at hc
  rw [mul_assoc,←pow_two] at hd
  rw [map_inv₀,mul_assoc,inv_mul_cancel₀ ht'.ne',mul_one] at he
  exact table a.fourteen (b.twelve h₁) (c.twelve h₂) d.fourteen (e.twelve h₃)
    ht hs hxy hyz (by rw [mul_le_iff_le_one_left ht'])
    (by rw [mul_le_iff_le_one_left (pow_pos ht' 2)]) ha hb hc hd he

end Residue
end HalfFan

end Directions.BandGap.Lift

