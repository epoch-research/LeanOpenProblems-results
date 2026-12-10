import Submission.Core
import Submission.StatusMaster
import Submission.StatusGraph

namespace E595
universe u
open E595Status E595Master

theorem status_exists {L : Type u} (B : SimpleGraph L) [Nonempty L] :
    ∃ (V : Type u) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ c : V → V → ℕ, SymmColor c → Safe G c → ∃ R : L → L → Set ℕ,
        SymmColor R ∧ ∀ d S, Wild B S → (∀ l ∈ S, B.Adj d l) →
          ∃ f : L → ℕ, (∀ l ∈ S, f l ∉ R d l) ∧
            (∀ l ∈ S, ∀ k ∈ S, f l = f k → f l ∈ R l k) := by
  classical
  let D := L × Center B
  let root : D → L := Prod.fst
  let pts (d : D) := {l ∈ d.2.1 | B.Adj d.1 l}
  let ce : D → Slot B := fun d => centerSlot d.1 d.2
  obtain ⟨oI,wI⟩ := exists_wellFoundedLT (Round L)
  let := oI
  let := wI
  obtain ⟨oK,wK⟩ := exists_wellFoundedLT (Key L D)
  let := oK
  let := wK
  let I := J L D
  let G := graph I B
  refine ⟨_,G,graph_free I B,?_⟩
  intro c _hs safe
  let tr (a b : I → Letter B) : Option ℕ := if G.Adj a b then some (c a b) else none
  have ht {a b n} (h : tr a b = some n) : G.Adj a b ∧ c a b = n := by
    by_cases ha : G.Adj a b
    · exact ⟨ha, by simpa [tr, ha] using h⟩
    · simp [tr, ha] at h
  have split (x y : Bundle L D (Slot B)) (t : I) (d : D) (l : L) (hh : ∀u<t,x u = y u)
      (hx : x t = ce d) (hy : y t = pointSlot B) (hl : l ∈ pts d) :
      ∃ n, tr (row x (root d)) (row y l) = some n := by
    obtain ⟨hm,ha⟩ := hl
    have hadj := row_adj t d.2 hx hy hh ha hm
    exact ⟨_, if_pos hadj⟩
  obtain ⟨R, hR, h⟩ := exists_registry (B:=L) (D:=D) (@row _ B I) tr root pts (pointSlot B) ce split
    (fun w a b n h1 h2 h3 => safe w a b (ht h1).1 (ht h2).1 (ht h3).1 ((ht h1).2.trans (ht h2).2.symm)
      ((ht h2).2.trans (ht h3).2.symm))
  refine ⟨R,hR,?_⟩
  intro d S wild hs
  let z : D := (d,⟨S,isTF_of_cliqueFreeOn B S wild.1⟩)
  obtain ⟨f,hf,hg⟩ := h z
  exact ⟨f,fun l hl => hf l ⟨hl,hs l hl⟩, fun l hl k hk he => hg l ⟨hl,hs l hl⟩ k ⟨hk,hs k hk⟩ he⟩

end E595

#print axioms E595.status_exists
