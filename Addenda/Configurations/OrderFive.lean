module

public import Addenda.Configurations.OrderReal

/-!
# Removing the auxiliary factor five from the base order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Conductor

open Directions.Torsion IntermediateField

variable {x y u v w z p q : ℂ} {n h d e k : ℕ}

def omitPair (w x : ℂ) := x ≠ w ∧ conj x ≠ w

theorem omitPair.conjugate (h : omitPair w x) : omitPair w (conj x) :=
  ⟨h.2,by rw [conj_conj];exact h.1⟩

theorem omit_square (hx : x^5 = 1) (hn : x ≠ 1) :
    omitPair (x^2) 1 ∧ omitPair (x^2) x := by
  have hu := pow_unit (by decide) hx
  have h₁ : 1 ≠ x^2 := fun he => hn (by
    simpa only [pow_one] using lower (h := 1) hx (by decide : Nat.Coprime 2 5) he.symm)
  have h₂ : x ≠ x^2 := by
    intro he
    rw [pow_two] at he
    exact hn (mul_left_cancel₀ (unit_ne hu) (he.symm.trans (mul_one x).symm))
  have h₃ : conj x ≠ x^2 := by
    intro he
    have hd : x^3 = 1 := by rw [pow_succ,←he,mul_comm,unit_conj hu]
    exact hn (by simpa only [pow_one] using lower (h := 1) hx (by decide : Nat.Coprime 3 5) hd)
  exact ⟨⟨h₁,by rw [map_one];exact h₁⟩,h₂,h₃⟩

theorem omit_one (hx : x ≠ 1) : omitPair 1 x := by
  refine ⟨hx,fun h => hx ?_⟩
  rw [←conj_conj x,h,map_one]

/-- One fifth root is absent from the six frequencies. -/
theorem omit_fifth (hx : x^5 = 1) (hy : y^5 = 1) :
    ∃ w : ℂ, w^5 = 1 ∧ omitPair w x ∧ omitPair w y ∧ omitPair w (x*conj y) := by
  by_cases ha : x = 1
  · subst x
    rw [one_mul]
    by_cases hb : y = 1
    · subst y
      have hg := Apex.edge_root (by decide : 0 < 5)
      have ht : omitPair (Apex.edge 5) 1 := by
        simpa [omitPair] using (hg.ne_one (by decide)).symm
      exact ⟨_,hg.pow_eq_one,ht,ht,ht.conjugate⟩
    have ht := omit_square hy hb
    exact ⟨y^2,by rw [pow_right_comm,hy,one_pow],ht.1,ht.2,ht.2.conjugate⟩
  have ht := omit_square hx ha
  by_cases hb : y = 1
  · subst y
    rw [map_one,mul_one]
    exact ⟨x^2,by rw [pow_right_comm,hx,one_pow],ht.2,ht.1,ht.2⟩
  by_cases he : x*conj y = 1
  · have he' : x = y := mul_right_cancel₀ (unit_ne (by
      rw [norm_conj];exact pow_unit (by decide) hy)) (he.trans (unit_conj
        (pow_unit (by decide) hy)).symm)
    rw [he,←he']
    exact ⟨x^2,by rw [pow_right_comm,hx,one_pow],ht.2,ht.2,ht.1⟩
  exact ⟨1,one_pow _,omit_one ha,omit_one hb,omit_one he⟩


theorem missing (hx : x^5 = 1) (hw : w^5 = 1) (hne : x ≠ w) :
    x^4 + w*x^3 + w^2*x^2 + w^3*x + w^4 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination hx-hw

theorem pair_four (hx : x^5 = 1) (hw : w^5 = 1) (ho : omitPair w x) (p : ℂ) :
    pair x p 4 + w*pair x p 3 + w^2*pair x p 2 + w^3*pair x p 1 + w^4*pair x p 0 = 0 := by
  unfold pair
  linear_combination p*missing hx hw ho.1 - (conj p)*missing (conjugate hx) hw ho.2

theorem pair_five (hx : x^5 = 1) (p : ℂ) : pair x p 5 = pair x p 0 := by
  rw [pair,pair,hx,conjugate hx,pow_zero,pow_zero]

theorem balance_five (hx : x^5 = 1) (hy : y^5 = 1)
    (he : ∀ t : ℕ, t < 4 → pair x p t + pair y q t + pair (x*conj y) u t = 0) :
    Balanced x y (x*conj y) p q u := by
  obtain ⟨w,hw,h₁,h₂,h₃⟩ := omit_fifth hx hy
  have hz : (x*conj y)^5 = 1 := by rw [mul_pow,hx,conjugate hy,one_mul]
  apply balance
  intro t ht
  by_cases h : t < 4
  · exact he t h
  rcases (show t = 4 ∨ t = 5 by omega) with rfl|rfl
  · linear_combination pair_four hx hw h₁ p + pair_four hy hw h₂ q + pair_four hz hw h₃ u
      - w*(he 3 (by decide)) - w^2*(he 2 (by decide)) - w^3*(he 1 (by decide))
      - w^4*(he 0 (by decide))
  rw [pair_five hx,pair_five hy,pair_five hz]
  exact he 0 (by decide)


theorem five_to_one (hx : x^(5*h) = 1) (hy : x^(3*h) = 1) : x^h = 1 := by
  rw [pow_mul'] at hx hy
  have h₁ := lower (h := 1) hx (by decide : Nat.Coprime 3 5) hy
  rwa [pow_one] at h₁

theorem strip (hh : 6 ∣ h) (hz : z^h = 1) (hp : p ∈ ℚ⟮z⟯) (hq : q ∈ ℚ⟮z⟯)
    (hr : conj p = p) (hs : conj q = q) (hp₀ : p ≠ 0) (hq₀ : q ≠ 0)
    (ho : ‖p‖ ≠ 1) (ho' : ‖q‖ ≠ 1) (hap : p^2 ≠ q^2)
    (hn : 0 < 5*h) (hx : x^(5*h) = 1) (hy : y^(5*h) = 1)
    (heq : realEq p q x y) : x^h = 1 ∧ y^h = 1 := by
  have hk (r : ℕ) (hr : r.Prime) (ht : r ≤ 4) : r ∣ h := by
    apply dvd_trans _ hh
    interval_cases r <;> revert hr <;> decide
  obtain ⟨c,hc,hu⟩ := step hn hk
  have hzn : z^(5*h) = 1 := by rw [pow_mul',hz,one_pow]
  have ht {t : ℂ} (ht : t^(5*h) = 1) : (t^(h*c))^5 = 1 := by
    rw [←pow_mul,show h*c*5 = 5*h*c by ring,pow_mul,ht,one_pow]
  have hb : Balanced (x^(h*c)) (y^(h*c)) (x^(h*c)*conj (y^(h*c)))
      (-q*x) (p*y) (x*conj y) := by
    apply balance_five (ht hx) (ht hy)
    intro t ht
    have h := heq.power hn (hu _ ht) hzn (by rw [pow_succ,pow_mul,pow_mul,hz,one_pow,one_pow,one_mul])
      hp hq hx hy
    rw [realEq,pow_succ,pow_succ,pow_mul,pow_mul] at h
    simp only [pair,map_mul,map_neg,conj_conj,hr,hs,mul_pow,map_pow] at h ⊢
    linear_combination h
  rcases classify (dvd_trans (by decide : 2 ∣ 6) hh) hr hs hp₀ hq₀ ho ho' hap hn hx hy heq hc hb
    with h|⟨h₁,h₂,_⟩
  · exact h
  exact ⟨five_to_one hx h₁,five_to_one hy h₂⟩


theorem reduce_six (hpos : 0 < h) (hh : 6 ∣ h) (hz : z^h = 1)
    (hp : p ∈ ℚ⟮z⟯) (hq : q ∈ ℚ⟮z⟯) (hr : conj p = p) (hs : conj q = q)
    (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (ho : ‖p‖ ≠ 1) (ho' : ‖q‖ ≠ 1)
    (hap : p^2 ≠ q^2)
    (hx : ∃ m : ℕ, 0 < m ∧ x^m = 1) (hy : ∃ m : ℕ, 0 < m ∧ y^m = 1)
    (hm : fan p x = fan q y) :
    (x^h = 1 ∧ y^h = 1) ∨
    (x^(3*h) = 1 ∧ y^(3*h) = 1 ∧ (x*y)^h = 1 ∧ triangle p q x y) := by
  have hh' : 30 ∣ 5*h := mul_dvd_mul (dvd_refl 5) hh
  have hz' : z^(5*h) = 1 := by rw [pow_mul',hz,one_pow]
  have hn := Nat.mul_pos (by decide : 0 < 3) hpos
  have he : x^(5*(3*h)) = 1 ∧ y^(5*(3*h)) = 1 := by
    rw [mul_left_comm 5 3 h]
    rcases reduce_pair (Nat.mul_pos (by decide) hpos) hh' hz' hp hq hr hs hp₀ hq₀ ho ho'
      hap hx hy hm with ⟨h₁,h₂⟩|⟨h₁,h₂,_⟩
    · exact ⟨by rw [pow_mul',h₁,one_pow],by rw [pow_mul',h₂,one_pow]⟩
    exact ⟨h₁,h₂⟩
  have hn' := Nat.mul_pos (by decide : 0 < 5) hn
  have heq := realEq_of_fan (pow_unit hn' he.1) (pow_unit hn' he.2) hr hs ho ho' hm
  have hz₃ : z^(3*h) = 1 := by rw [pow_mul',hz,one_pow]
  have hr' := strip (dvd_mul_of_dvd_right hh 3) hz₃ hp hq hr hs hp₀ hq₀ ho ho' hap
    hn' he.1 he.2 heq
  have hb : Balanced (x^h) (y^h) (x^h*conj (y^h)) (-q*x) (p*y) (x*conj y) := by
    apply realEq.balance hr hs
    intro t _
    have ht : (h*t+1).Coprime h := (Nat.coprime_mul_left_add_left _ _ _).mpr (Nat.coprime_one_left _)
    have hc := (ht.of_dvd_right (dvd_trans (by decide : 3 ∣ 6) hh)).mul_right ht
    exact heq.power hn hc hz₃ (by rw [pow_succ,pow_mul,hz,one_pow,one_mul]) hp hq hr'.1 hr'.2
  exact classify (dvd_trans (by decide : 2 ∣ 6) hh) hr hs hp₀ hq₀ ho ho' hap hn hr'.1 hr'.2
    heq (Nat.coprime_one_left _) (by simpa only [mul_one] using hb)

end Conductor

end Directions
