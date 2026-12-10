import Submission.PDRichCount

/-! # Extraction of a core all of whose right ends are simultaneously rich -/

namespace Erdos571.PDRich

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pinning a single proper interior position uses two proper segment bounds. -/
theorem pin {j B : ℕ} {A : Finset (PDW V j)} (hb : PDProperBound A B)
    {i : ℕ} (hi : 0 < i) (hi' : i < j) (x y z : V) :
    ((pdFib A x y).filter fun w ↦ w ⟨i, by omega⟩ = z).card ≤ B*B :=
  (card_pdFib_pin_le A i hi'.le x y z).trans <| Nat.mul_le_mul
    (hb 0 i hi hi' (by omega) x z) (hb i (j-i) (by omega) (by omega) (by omega) z y)

/-- Vertices reached by walks of exactly `k` edges from a fixed start. -/
private noncomputable def ends (G : SimpleGraph V) (k : ℕ) (v : V) : Finset V :=
  ((pdWalks G k).filter (fun p ↦ p 0 = v)).image (fun p ↦ p (Fin.last k))

private theorem card_ends {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hd : ∀ v, G.degree v ≤ D) (k : ℕ) (v : V) : (ends G k v).card ≤ D^k :=
  card_image_le.trans (card_pdWalks_first_le hd k v)

private theorem mem_ends_seg {G : SimpleGraph V} {j i k : ℕ} {w : PDW V j}
    (hw : w ∈ pdWalks G j) (h : i+k ≤ j) : w ⟨i+k,by omega⟩ ∈ ends G k (w ⟨i,by omega⟩) :=
  mem_image.mpr ⟨pdSeg w i k h, mem_filter.mpr ⟨pdSeg_mem_walks hw _ _ h, rfl⟩, rfl⟩

open Classical in
/-- The two core shores may overlap as sets of actual host vertices. Their
individual degree conditions concern actual, not tagged, neighbor labels. -/
structure CoreData (G : SimpleGraph V) {j : ℕ} (A : Finset (PDW V j)) (b t k : ℕ) where
  tag : V
  left : Finset V
  size : left.card = t
  tagged : ∀ x ∈ left, G.Adj tag x
  Z : Finset V
  Y : Finset V
  nz : Z.Nonempty
  ny : Y.Nonempty
  degZ : ∀ z ∈ Z, k < (Y.filter (G.Adj z)).card
  degY : ∀ y ∈ Y, k < (Z.filter (G.Adj · y)).card
  rich : ∀ x ∈ left, ∀ y ∈ Y, b < (pdFib A x y).card

/-- Host-independent density loss and common-neighborhood loss. -/
def charge (K M B j : ℕ) := (K+1)^j*M*(B*B)
def loss (C t : ℕ) := 2*C*(4*C)^t

private theorem localize {j b M d n : ℕ} (hj : 2 ≤ j) (A : Finset (PDW (Fin n) j))
    (hbad : n*d^j < M*(pdHeavy b A).card) :
    ∃ a, d^j < M*((pdHeavy b A).filter fun w ↦ w ⟨1, by omega⟩ = a).card := by
  classical
  by_contra! h
  have he := card_eq_sum_card_fiberwise (s := pdHeavy b A) (t := univ)
    (f := fun w ↦ w ⟨1, by omega⟩) (fun _ _ ↦ mem_univ _)
  rw [he, mul_sum] at hbad
  have hle := sum_le_sum (s := (univ : Finset (Fin n))) (fun a _ ↦ h a)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hle
  omega

/-- Common left packet plus minimum-degree terminal core, from failure of the
claimed heavy estimate. `b` may be increased to reserve later path choices. -/
theorem extract {K j b M B d n t k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hj : 2 ≤ j) (ht : 0 < t) (dlarge : 4*charge K M B j*t+1 ≤ d)
    (blarge : 2*k*(B*B)*loss (charge K M B j) t ≤ b)
    (hd : ∀ v, G.degree v ≤ K*d) {A : Finset (PDW (Fin n) j)}
    (hA : A ⊆ pdPaths G j) (hB : PDProperBound A B)
    (hbad : n*d^j < M*(pdHeavy b A).card) : Nonempty (CoreData G A b t k) := by
  classical
  let D := (K+1)*d
  let N := D^(j-1)
  let C := charge K M B j
  have hD : 0 < D := Nat.mul_pos (Nat.zero_lt_succ _) (by omega)
  have hN : 0 < N := pow_pos hD _
  have hdD : d ≤ D := Nat.le_mul_of_pos_left d (Nat.zero_lt_succ _)
  have hmax (v) : G.degree v ≤ D := (hd v).trans (Nat.mul_le_mul_right d (by omega))
  obtain ⟨a,ha⟩ := localize hj A hbad
  let H := (pdHeavy b A).filter fun w ↦ w ⟨1,by omega⟩ = a
  let X := G.neighborFinset a
  let Y := ends G (j-1) a
  let r (x y : Fin n) := b < (pdFib A x y).card
  let E := (X ×ˢ Y).filter fun p ↦ r p.1 p.2
  let ep (w : PDW (Fin n) j) := (w 0,w (Fin.last j))
  have hX : X.card ≤ D := by simpa [X] using hmax a
  have hY : Y.card ≤ N := card_ends hmax _ _
  have hm (w) (hw : w ∈ H) : ep w ∈ E := by
    obtain ⟨hw,hw1⟩ := mem_filter.mp hw
    obtain ⟨hw,hr⟩ := mem_filter.mp hw
    have hwalk := (mem_pdPaths.mp (hA hw)).1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hr⟩
    · apply (G.mem_neighborFinset _ _).mpr
      rw [← hw1]; exact (mem_pdWalks.mp hwalk ⟨0,by omega⟩).symm
    · dsimp [ep, Y]; rw [← hw1]
      convert mem_ends_seg (i := 1) (k := j-1) hwalk (by omega) using 1
      congr 2; ext; dsimp; omega
  have hf (p : Fin n × Fin n) (_hp : p ∈ E) : (H.filter (ep · = p)).card ≤ B*B := by
    refine le_trans (card_le_card ?_) (pin hB (i := 1) (by decide) (by omega) p.1 p.2 a)
    intro w hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    obtain ⟨hw,hw1⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_pdFib.mpr ⟨(mem_filter.mp hw).1,congrArg Prod.fst he,
      congrArg Prod.snd he⟩, hw1⟩
  have count := card_le_mul_card_image_of_maps_to hm (B*B) hf
  change H.card ≤ B*B*E.card at count
  have dens : D*N < C*mass X Y r := calc
    _ = (K+1)^j * d^j := by
      change D*D^(j-1) = _
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j), mul_pow]
    _ < (K+1)^j * (M*H.card) := Nat.mul_lt_mul_of_pos_left ha (by positivity)
    _ ≤ (K+1)^j * (M*(B*B*E.card)) := by gcongr
    _ = _ := by
      have hc : E.card = mass X Y r := by
        convert card_pairs X Y r using 2
        ext p; simp [E]
      rw [hc]; dsimp [C,charge]; ring
  obtain ⟨U,hU,hu,T,hT,hlarge,hcommon⟩ := common X Y r hD hN hX hY dens t
    (by change 4*charge K M B j*t ≤ D; omega)
  obtain ⟨u,hUu⟩ := card_pos.mp (hu.symm ▸ ht : 0 < U.card)
  have Tne : T.Nonempty := card_pos.mp (by by_contra! h; rw [Nat.eq_zero_of_le_zero h, mul_zero] at hlarge; omega)
  let Z := ends G (j-1) u
  have hZ : Z.card ≤ N := card_ends hmax _ _
  let S := A.filter fun w ↦ w 0 = u ∧ w (Fin.last j) ∈ T
  have lb : b*T.card < S.card := calc
    _ = ∑ _y ∈ T, b := by simp [mul_comm]
    _ < ∑ y ∈ T, (pdFib A u y).card := sum_lt_sum_of_nonempty Tne (hcommon u hUu)
    _ = S.card := by
      rw [card_eq_sum_card_fiberwise (s := S) (t := T) (f := fun w ↦ w (Fin.last j))
        (fun w hw ↦ (mem_filter.mp hw).2.2)]
      refine sum_congr rfl fun y hy ↦ ?_
      congr 1
      ext w; simp [S]; aesop
  let E' := (Z ×ˢ T).filter (fun p ↦ G.Adj p.1 p.2)
  let term (w : PDW (Fin n) j) := (w ⟨j-1,by omega⟩, w (Fin.last j))
  have hl (w) (hw : w ∈ S) : term w ∈ E' := by
    obtain ⟨hw,h0,hT⟩ := mem_filter.mp hw
    have hwalk := (mem_pdPaths.mp (hA hw)).1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,hT⟩,?_⟩
    · simpa only [Z, term, ← h0, Nat.zero_add, Fin.zero_eta] using mem_ends_seg (i := 0) (k := j-1) hwalk (by omega)
    · convert mem_pdWalks.mp hwalk ⟨j-1,by omega⟩ using 2
      congr 1; ext; dsimp; omega
  have hf' (p : Fin n × Fin n) (_hp : p ∈ E') : (S.filter (term · = p)).card ≤ B*B := by
    refine le_trans (card_le_card ?_) (pin hB (i := j-1) (by omega) (by omega) u p.2 p.1)
    intro w hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    obtain ⟨hw,h0,_⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_pdFib.mpr ⟨hw,h0,congrArg Prod.snd he⟩,congrArg Prod.fst he⟩
  have ub := card_le_mul_card_image_of_maps_to hl (B*B) hf'
  change S.card ≤ B*B*E'.card at ub
  have corebudget : k*(Z.card+T.card) < mass Z T G.Adj := by
    apply Nat.lt_of_mul_lt_mul_left (a := B*B)
    calc
      _ ≤ B*B*(k*(N+N)) := by gcongr; exact (card_le_card hT).trans hY
      _ = (2*k*(B*B))*N := by ring
      _ ≤ (2*k*(B*B))*(loss C t*T.card) := Nat.mul_le_mul_left _ hlarge
      _ = (2*k*(B*B)*loss C t)*T.card := by ring
      _ ≤ b*T.card := Nat.mul_le_mul_right _ blarge
      _ < S.card := lb
      _ ≤ _ := by
        have hc : E'.card = mass Z T G.Adj := by
          convert card_pairs Z T G.Adj using 2
          ext p; simp [E']
        rwa [hc] at ub
  obtain ⟨Z',hZ',T',hT',hz',ht',dZ,dT⟩ := core G.Adj k Z T corebudget
  exact ⟨⟨a,U,hu,fun x hx ↦ (G.mem_neighborFinset _ _).mp (hU hx),Z',T',hz',ht',dZ,dT,
    fun x hx y hy ↦ hcommon x hx y (hT' hy)⟩⟩

end Erdos571.PDRich
