module

public import Directions.Occupancy.FourDensity

/-!
# Four labels and fifth roots

If every three distinct labels include the product of the other two,
then a set of four or more labels is exactly the four nonidentity
fifth roots. No hypothesis on the parity of the ambient group is needed.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

variable {S : Finset ℂˣ} {x y z w : ℂˣ}

def TripleLaw (S : Finset ℂˣ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
    x*y = z ∨ x*z = y ∨ y*z = x

theorem TripleLaw.no_one (h : TripleLaw S) (hs : 4 ≤ S.card) : 1 ∉ S := by
  intro he
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp
    (show 2 < (S.erase 1).card by rw [card_erase_of_mem he]; omega)
  obtain ⟨a1,ha⟩ := mem_erase.mp ha
  obtain ⟨b1,hb⟩ := mem_erase.mp hb
  obtain ⟨c1,hc⟩ := mem_erase.mp hc
  have hl := h 1 he a ha b hb a1.symm b1.symm ab
  have hr := h 1 he a ha c hc a1.symm c1.symm ac
  simp only [one_mul,ab,ac,Ne.symm ab,Ne.symm ac,false_or] at hl hr
  exact bc (mul_left_cancel (hl.trans hr.symm))

theorem TripleLaw.oriented (h : TripleLaw S) (h1 : 1 ∉ S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (xw : x ≠ w) (yw : y ≠ w) (zw : z ≠ w) (he : x*y = z) (hf : y*w = x) :
    w^5 = 1 := by
  have x1 : x ≠ 1 := fun e => h1 (e ▸ hx)
  have hA : x*z = w := by
    rcases h x hx z hz w hw xz xw zw with a|a|a
    · exact a
    · exact (yw (mul_left_cancel (he.trans a.symm))).elim
    · have : x*x = x*1 := by
        rw [mul_one]
        calc x*x = (x*y)*w := by rw [mul_assoc,hf]
             _ = x := by rw [he,a]
      exact (x1 (mul_left_cancel this)).elim
  have hB : z*w = y := by
    rcases h y hy z hz w hw yz yw zw with b|b|b
    · exact (xy (mul_right_cancel (hA.trans b.symm))).elim
    · exact (xz (hf.symm.trans b)).elim
    exact b
  have hwz : z*w^2 = x := by rw [pow_two,← mul_assoc,hB,hf]
  have hw' : w^2*y = 1 := by
    apply mul_left_cancel (a := z)
    rw [← mul_assoc,hwz,he,mul_one]
  have hz' : z*w^3 = 1 := by rw [pow_succ',← mul_assoc,hB,mul_comm,hw']
  have hw'' : x*w = 1 := by rw [← hwz,mul_assoc,← pow_succ,hz']
  calc
    w^5 = (x*z)*w^4 := by rw [hA,← pow_succ']
    _ = (x*w)*(z*w^3) := by rw [pow_succ]; ac_rfl
    _ = 1 := by rw [hw'',hz',one_mul]

theorem TripleLaw.fifth (h : TripleLaw S) (hs : 4 ≤ S.card) (hw : w ∈ S) :
    w^5 = 1 := by
  have h1 := h.no_one hs
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp
    (show 2 < (S.erase w).card by rw [card_erase_of_mem hw]; omega)
  obtain ⟨xw,hx⟩ := mem_erase.mp hx
  obtain ⟨yw,hy⟩ := mem_erase.mp hy
  obtain ⟨zw,hz⟩ := mem_erase.mp hz
  have go (a b c : ℂˣ) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (aw : a ≠ w) (bw : b ≠ w) (cw : c ≠ w) (e : a*b = c) : w^5 = 1 := by
    rcases h a ha b hb w hw ab aw bw with f|f|f
    · exact (cw (e.symm.trans f)).elim
    · exact h.oriented h1 hb ha hc hw ab.symm bc ac bw aw cw ((mul_comm ..).trans e) f
    exact h.oriented h1 ha hb hc hw ab ac bc aw bw cw e f
  rcases h x hx y hy z hz xy xz yz with e|e|e
  · exact go _ _ _ hx hy hz xy xz yz xw yw zw e
  · exact go _ _ _ hx hz hy xz xy yz.symm xw zw yw e
  exact go _ _ _ hy hz hx yz xy.symm xz.symm yw zw xw e

theorem TripleLaw.card (h : TripleLaw S) (hs : 4 ≤ S.card) : S.card = 4 := by
  have hb : coords S ⊆ (roots 5).erase 1 := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    exact mem_erase.mpr ⟨fun e => h.no_one hs ((Units.ext e : w = 1) ▸ hw),
      (mem_roots (by decide : 0 < 5)).mpr (congrArg Units.val (h.fifth hs hw))⟩
  have hc := card_le_card hb
  rw [card_coords,card_erase_of_mem (one_mem_roots (by decide : 0 < 5)),
    card_roots (by decide : 0 < 5)] at hc
  omega

end Phase

end Directions
