module

public import Lift30.Background.Rigidity.QuadSumBox

/-!
# Four nonnegative slack variables for an oriented configuration
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Parts

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Flank Turn.Three
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
def Left (t i k : ℕ) := (t-1+i≤k ∨ k+2≤ i)

def Right (t i j v : ℕ) :=
  (t+j≤v ∨ t-2+v≤j ∧ j+3≤t+i+v ∨ 2*t-2+i+v≤j)

def budget (N t i j k v : ℕ) := N=6*t-4+2*i+j+k+v

def domain (N t : ℕ) := area N fun i j k v =>
  budget N t i j k v ∧ Left t i k ∧ Right t i j v

theorem domain_mem : (i,j,k,v)∈domain N t ↔
    budget N t i j k v ∧ Left t i k ∧ Right t i j v := by
  rw [domain,area_mem]
  exact ⟨fun h => h.2.2.2.2,fun h => by have := h.1;unfold budget at this;exact
    ⟨by omega,by omega,by omega,by omega,h⟩⟩

theorem data_iff (ht : 3≤t) (hv : N=a+c+v) (ha : a=2*t-2+i)
    (hb : b=a+t+j) (hc : c=b+t+k) :
    Oriented N t a b c ↔ (i,j,k,v)∈domain N t := by
  rw [domain_mem]
  have hN : budget N t i j k v := by unfold budget;omega
  have h₁ : First N t a b c ↔ Left t i k := by unfold First Left;omega
  have h₂ : Third N t a b c ↔ Right t i j v := by unfold Third Right;omega
  constructor
  · exact fun h => ⟨hN,h₁.mp h.1.ab,h₂.mp h.1.bc⟩
  rintro ⟨-,h,h'⟩
  exact ⟨⟨ht,by omega,by omega,by omega,by omega,h₁.mpr h,.inl (by omega),h₂.mpr h'⟩,by omega⟩

def scene (g : ℂ) (t i j k : ℕ) :=
  sample g t (2*t-2+i) (3*t-2+i+j) (4*t-2+i+j+k)

theorem instance_of (ht : 3≤t) (h : (i,j,k,v)∈domain N t) :
    Oriented N t (2*t-2+i) (3*t-2+i+j) (4*t-2+i+j+k) := by
  have hq := (domain_mem.mp h).1
  unfold budget at hq
  exact (data_iff ht (by omega) rfl (by omega) (by omega)).mpr h

theorem geometric_count (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    ((peak g N t).image affineClass).card=(domain N t).card := by
  symm
  refine card_bij (fun x _ => affineClass (scene g t x.1 x.2.1 x.2.2.1)) ?_ ?_ ?_
  · rintro ⟨i,j,k,v⟩ h
    exact mem_image_of_mem _ ((instance_of ht h).1.peak hg)
  · rintro ⟨i,j,k,v⟩ h ⟨p,q,r,w⟩ h' he
    have hv := unique (instance_of ht h) (instance_of ht h') hg he
    have h₁ := (domain_mem.mp h).1
    have h₂ := (domain_mem.mp h').1
    unfold budget at h₁ h₂
    simp only [Prod.mk.injEq]
    omega
  intro C h
  obtain ⟨S,hs,rfl⟩ := mem_image.mp h
  obtain ⟨a,b,c,hf,he⟩ := exists_normal ht hp hg hs
  have ha := hf.1.first
  have hb := hf.1.next
  have hc := hf.1.last
  have hd := hf.2
  have hv := (data_iff (i:=a-(2*t-2)) (j:=b-(a+t)) (k:=c-(b+t)) (v:=N-(a+c))
    ht (by omega) (by omega) (by omega) (by omega)).mp hf
  refine ⟨_,hv,?_⟩
  simp only [scene]
  rw [show 2*t-2+(a-(2*t-2))=a by omega,
    show 3*t-2+(a-(2*t-2))+(b-(a+t))=b by omega,
    show 4*t-2+(a-(2*t-2))+(b-(a+t))+(c-(b+t))=c by omega,he]

end Turn.Parts

end Directions
