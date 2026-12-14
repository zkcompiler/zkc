module

public import Demonstrandum.Theory.Line.Verifier

/-!
# A hearing process read node by node

A verifier in code does not hear the values of the theory: it hears chunks of bytes, and reads
each one as a value of the type that the node it arrives at expects. Two hearing processes are
then one read through the other: `Hearing.Reads other hearing` says that `other`, which hears
other values, is `hearing` read node by node. At a node that hears, a reader of that node
takes the other value to a value or to nothing, and what follows is what follows the value
read, or a rejection where nothing is read. Coins, ends and rejections are the same on both
sides. The reader is a datum of each node, so a coin may select how the next value is read.
A rejection reads as a rejection only: inside a block the two sides then draw the same coins,
which is what carries the bound of a block over.

Along the reads, a path of other values is a path of values (`Hearing.Reads.translate`); a
path that does not read is none. What a lemma about the process of values states carries over
to the process of other values, once for every pair: an end with a transcript, which is an
end of the process of values (`Hearing.Reads.done_of_advance`), the bound on its blocks
(`Hearing.Reads.blocksAtMost`), the error of a block, which is the error after the values read
and nothing where they do not read (`readingError`, with its largest value), and the
round-by-round record of soundness (`RoundByRound.ofReads`), where the interaction of other
values accepts no more than the interaction of values.

A hearing process heard through one reader at every node (`Hearing.reading`) is one instance
(`Hearing.Reads.ofReading`).

SKELETON: real for soundness. Owed: the same with an extractor, for a statement of knowledge,
where the backward maps of the second are those of the first along the translated path.
-/

namespace Demonstrandum

open OracleSpec OracleComp

variable {Message Other CoinType : Type} {Coin : CoinType → Type} {Transcript : Type}

@[expose] public section

/-- A hearing process of other values is a hearing process of values read node by node. At a
node that hears, `read` takes the other value to a value, and what follows is related to what
follows the value; where it reads nothing the process rejects. Coins, ends and rejections
are the same. -/
inductive Hearing.Reads :
    Hearing Other CoinType Coin Transcript → Hearing Message CoinType Coin Transcript → Type where
  | done (transcript : Transcript) : Hearing.Reads (.done transcript) (.done transcript)
  | reject : Hearing.Reads .reject .reject
  | hear {heard : Other → Hearing Other CoinType Coin Transcript}
      {next : Message → Hearing Message CoinType Coin Transcript}
      (read : Other → Option Message)
      (reads : ∀ other message, read other = some message →
        Hearing.Reads (heard other) (next message))
      (refuses : ∀ other, read other = none → heard other = .reject) :
      Hearing.Reads (.hear heard) (.hear next)
  | coin {type : CoinType} {heard : Coin type → Hearing Other CoinType Coin Transcript}
      {next : Coin type → Hearing Message CoinType Coin Transcript}
      (reads : ∀ value, Hearing.Reads (heard value) (next value)) :
      Hearing.Reads (.coin type heard) (.coin type next)

namespace Hearing.Reads

/-- A path of other values as a path of values, along the reads: each heard value read by the
reader of its node, each coin kept. None where a value does not read or the path is no path
of the process. -/
def translate [DecidableEq CoinType] :
    {other : Hearing Other CoinType Coin Transcript} →
      {hearing : Hearing Message CoinType Coin Transcript} → Hearing.Reads other hearing →
        Path Other CoinType Coin → Option (Path Message CoinType Coin)
  | _, _, _, [] => some []
  | _, _, .hear read reads _, .heard said :: rest =>
    match found : read said with
    | some message => ((reads said message found).translate rest).map (.heard message :: ·)
    | none => none
  | _, _, .coin (type := type) reads, .coin said value :: rest =>
    if same : said = type then
      ((reads (same ▸ value)).translate rest).map (.coin said value :: ·)
    else none
  | _, _, .done _, _ :: _ => none
  | _, _, .reject, _ :: _ => none
  | _, _, .hear _ _ _, .coin _ _ :: _ => none
  | _, _, .coin _, .heard _ :: _ => none

end Hearing.Reads

/-- The error of a block after other values: the error after the values that they read as,
and nothing where they do not read. -/
def readingError [DecidableEq CoinType] {Claim : Type}
    {other : Claim → Hearing Other CoinType Coin Transcript}
    {hearing : Claim → Hearing Message CoinType Coin Transcript}
    (reads : ∀ claim, Hearing.Reads (other claim) (hearing claim))
    (error : Claim → Path Message CoinType Coin → ENNReal) :
    Claim → Path Other CoinType Coin → ENNReal :=
  fun claim path => match (reads claim).translate path with
    | some translated => error claim translated
    | none => 0

/-- The interaction that hears other values, each read as a value of this one by one reader
at every node; it accepts what this one accepts. -/
def Interaction.reading {Claim Output : Type} (read : Other → Option Message)
    (interaction : Interaction Message CoinType Coin Claim Transcript Output) :
    Interaction Other CoinType Coin Claim Transcript Output where
  hearing claim := (interaction.hearing claim).reading read
  accepts := interaction.accepts

/-- A hearing process heard through one reader at every node is the process read node by
node. -/
def Hearing.Reads.ofReading (read : Other → Option Message) :
    (hearing : Hearing Message CoinType Coin Transcript) →
      Hearing.Reads (hearing.reading read) hearing
  | .done transcript => .done transcript
  | .reject => .reject
  | .hear next => by
    rw [Hearing.reading]
    exact .hear read
      (fun other message found => by
        simp only [found]
        exact ofReading read (next message))
      (fun other refused => by simp [refused])
  | .coin _ next => .coin fun value => ofReading read (next value)

/-- Each interaction heard through one reader at every node is read node by node. -/
def Interaction.readsReading {Claim Output : Type} (read : Other → Option Message)
    (interaction : Interaction Message CoinType Coin Claim Transcript Output) (claim : Claim) :
    Hearing.Reads ((interaction.reading read).hearing claim) (interaction.hearing claim) :=
  Hearing.Reads.ofReading read (interaction.hearing claim)

end

public section

namespace Hearing.Reads

variable [DecidableEq CoinType]

@[simp] theorem translate_nil {other : Hearing Other CoinType Coin Transcript}
    {hearing : Hearing Message CoinType Coin Transcript} (reads : Hearing.Reads other hearing) :
    reads.translate [] = some [] := by
  cases reads <;> rfl

theorem translate_heard {heard : Other → Hearing Other CoinType Coin Transcript}
    {next : Message → Hearing Message CoinType Coin Transcript} (read : Other → Option Message)
    (reads : ∀ other message, read other = some message →
      Hearing.Reads (heard other) (next message))
    (refuses : ∀ other, read other = none → heard other = .reject)
    {said : Other} {message : Message} (found : read said = some message)
    (rest : Path Other CoinType Coin) :
    (Hearing.Reads.hear read reads refuses).translate (.heard said :: rest) =
      ((reads said message found).translate rest).map (.heard message :: ·) := by
  simp only [translate]
  split
  · rename_i read' found'
    obtain rfl := Option.some.inj (found'.symm.trans found)
    rfl
  · rename_i refused
    simp [found] at refused

theorem translate_heard_none {heard : Other → Hearing Other CoinType Coin Transcript}
    {next : Message → Hearing Message CoinType Coin Transcript} (read : Other → Option Message)
    (reads : ∀ other message, read other = some message →
      Hearing.Reads (heard other) (next message))
    (refuses : ∀ other, read other = none → heard other = .reject)
    {said : Other} (refused : read said = none) (rest : Path Other CoinType Coin) :
    (Hearing.Reads.hear read reads refuses).translate (.heard said :: rest) = none := by
  simp only [translate]
  split
  · rename_i found
    simp [found] at refused
  · rfl

@[simp] theorem translate_coin {type : CoinType}
    {heard : Coin type → Hearing Other CoinType Coin Transcript}
    {next : Coin type → Hearing Message CoinType Coin Transcript}
    (reads : ∀ value, Hearing.Reads (heard value) (next value)) (value : Coin type)
    (rest : Path Other CoinType Coin) :
    (Hearing.Reads.coin reads).translate (.coin type value :: rest) =
      ((reads value).translate rest).map (.coin type value :: ·) := by
  simp [translate]

omit [DecidableEq CoinType] in
/-- A node stands at a coin on one side where it does on the other. -/
theorem atCoin_eq {other : Hearing Other CoinType Coin Transcript}
    {hearing : Hearing Message CoinType Coin Transcript} (reads : Hearing.Reads other hearing) :
    other.atCoin = hearing.atCoin := by
  cases reads <;> rfl

/-- A path that ends with a heard value reads as the path before it, and then a value. -/
theorem translate_append_heard {other : Hearing Other CoinType Coin Transcript}
    {hearing : Hearing Message CoinType Coin Transcript} (reads : Hearing.Reads other hearing)
    (path : Path Other CoinType Coin) {said : Other} {translated : Path Message CoinType Coin}
    (found : reads.translate (path ++ [.heard said]) = some translated) :
    ∃ before message, reads.translate path = some before ∧
      translated = before ++ [.heard message] := by
  induction path generalizing other hearing translated with
  | nil =>
    cases reads with
    | hear read reads refuses =>
      cases read_said : read said with
      | some message =>
        rw [List.nil_append, translate_heard read reads refuses read_said] at found
        simp only [translate_nil, Option.map_some, Option.some.injEq] at found
        exact ⟨[], message, rfl, found.symm⟩
      | none =>
        rw [List.nil_append, translate_heard_none read reads refuses read_said] at found
        cases found
    | done _ | reject | coin _ => simp [translate] at found
  | cons step path held =>
    cases reads with
    | hear read reads refuses =>
      cases step with
      | heard first =>
        cases read_first : read first with
        | some message =>
          rw [List.cons_append, translate_heard read reads refuses read_first] at found
          obtain ⟨rest, inner, rfl⟩ := Option.map_eq_some_iff.mp found
          obtain ⟨before, last, sub, rfl⟩ := held (reads first message read_first) inner
          refine ⟨.heard message :: before, last, ?_, rfl⟩
          rw [translate_heard read reads refuses read_first, sub]
          rfl
        | none =>
          rw [List.cons_append, translate_heard_none read reads refuses read_first] at found
          cases found
      | coin type value => simp [translate] at found
    | coin reads =>
      cases step with
      | heard _ => simp [translate] at found
      | coin said value =>
        rename_i type _ _
        by_cases same : said = type
        · subst same
          rw [List.cons_append, translate_coin] at found
          obtain ⟨rest, inner, rfl⟩ := Option.map_eq_some_iff.mp found
          obtain ⟨before, last, sub, rfl⟩ := held (reads value) inner
          refine ⟨.coin said value :: before, last, ?_, rfl⟩
          rw [translate_coin, sub]
          rfl
        · simp [translate, same] at found
    | done _ | reject => simp [translate] at found

/-- Where the process of other values goes along a path, either it has rejected, or the path
reads as a path along which the process of values goes, the two nodes reached are read one
through the other, and a longer path reads as the translated path and then what follows reads
from the nodes reached. -/
theorem translate_of_advance {other : Hearing Other CoinType Coin Transcript}
    {hearing : Hearing Message CoinType Coin Transcript} (reads : Hearing.Reads other hearing)
    (path : Path Other CoinType Coin) {later : Hearing Other CoinType Coin Transcript}
    (advanced : other.advance path = some later) :
    later = .reject ∨ ∃ translated after, ∃ rest : Hearing.Reads later after,
      reads.translate path = some translated ∧ hearing.advance translated = some after ∧
      ∀ more, reads.translate (path ++ more) =
        (rest.translate more).map (translated ++ ·) := by
  induction path generalizing other hearing with
  | nil =>
    simp only [Hearing.advance, Option.some.injEq] at advanced
    subst advanced
    exact .inr ⟨[], hearing, reads, translate_nil reads, by simp [Hearing.advance],
      fun more => by simp⟩
  | cons step path held =>
    cases reads with
    | hear read reads refuses =>
      cases step with
      | heard said =>
        simp only [Hearing.advance] at advanced
        cases read_said : read said with
        | some message =>
          rcases held (reads said message read_said) advanced with stuck | ⟨translated, after,
            rest, found, reached, extend⟩
          · exact .inl stuck
          refine .inr ⟨.heard message :: translated, after, rest, ?_, reached, fun more => ?_⟩
          · rw [translate_heard read reads refuses read_said, found]
            rfl
          · rw [List.cons_append, translate_heard read reads refuses read_said, extend,
              Option.map_map]
            rfl
        | none =>
          rw [refuses said read_said] at advanced
          cases path with
          | nil => cases advanced; exact .inl rfl
          | cons _ _ => simp [Hearing.advance] at advanced
      | coin _ _ => simp [Hearing.advance] at advanced
    | coin reads =>
      cases step with
      | heard _ => simp [Hearing.advance] at advanced
      | coin said value =>
        rename_i type _ _
        by_cases same : said = type
        · subst same
          simp only [Hearing.advance, dite_true] at advanced
          rcases held (reads value) advanced with stuck | ⟨translated, after, rest, found,
            reached, extend⟩
          · exact .inl stuck
          refine .inr ⟨.coin said value :: translated, after, rest, ?_, ?_, fun more => ?_⟩
          · rw [translate_coin, found]
            rfl
          · simpa [Hearing.advance] using reached
          · rw [List.cons_append, translate_coin, extend, Option.map_map]
            rfl
        · simp [Hearing.advance, same] at advanced
    | done _ | reject => simp [Hearing.advance] at advanced

/-- Where the process of other values ends with a transcript, the process of values ends with
the same transcript along the path read. So a process of values that never ends with one
transcript has no process of other values that does. -/
theorem done_of_advance {other : Hearing Other CoinType Coin Transcript}
    {hearing : Hearing Message CoinType Coin Transcript} (reads : Hearing.Reads other hearing)
    (path : Path Other CoinType Coin) {transcript : Transcript}
    (advanced : other.advance path = some (.done transcript)) :
    ∃ translated, hearing.advance translated = some (.done transcript) := by
  rcases translate_of_advance reads path advanced with stuck | ⟨translated, after, rest, _,
    reached, _⟩
  · cases stuck
  · cases rest
    exact ⟨translated, reached⟩

/-- The coins of a block of the process of other values read as the coins of a block of the
process of values, drawn alike. -/
theorem translate_block [∀ type, SampleableType (Coin type)]
    {other : Hearing Other CoinType Coin Transcript}
    {hearing : Hearing Message CoinType Coin Transcript} (reads : Hearing.Reads other hearing) :
    (fun drawn => reads.translate drawn.1) <$> other.block =
      (fun drawn => some drawn.1) <$> hearing.block := by
  induction reads with
  | done _ | reject | hear _ _ _ => simp [Hearing.block]
  | coin reads held =>
    rename_i type heard next
    simp only [Hearing.block, map_bind]
    refine bind_congr fun value => ?_
    have key := congrArg
      (fun drawn => (fun found : Option (Path Message CoinType Coin) =>
        found.map (.coin type value :: ·)) <$> drawn) (held value)
    simp only [Functor.map_map] at key
    simpa [map_bind, map_eq_bind_pure_comp, translate_coin] using key

omit [DecidableEq CoinType] in
/-- The bound on the blocks of the process of values bounds those of the process of other
values, which has a rejection where the other value does not read. -/
theorem blocks {other : Hearing Other CoinType Coin Transcript}
    {hearing : Hearing Message CoinType Coin Transcript} (reads : Hearing.Reads other hearing) :
    (∀ count, hearing.blocksAtMost count → other.blocksAtMost count) ∧
      (∀ count, hearing.blocksInside count → other.blocksInside count) := by
  induction reads with
  | done _ | reject => exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  | hear read reads refuses held =>
    refine ⟨fun count bounded said => ?_, fun count bounded said => ?_⟩ <;>
      cases read_said : read said with
      | some message => exact (held said message read_said).1 count (bounded message)
      | none => rw [refuses said read_said]; trivial
  | coin reads held =>
    refine ⟨fun count bounded => ?_, fun count bounded value => (held value).2 count
      (bounded value)⟩
    cases count with
    | zero => exact bounded
    | succ count => exact fun value => (held value).2 count (bounded value)

omit [DecidableEq CoinType] in
theorem blocksAtMost {other : Hearing Other CoinType Coin Transcript}
    {hearing : Hearing Message CoinType Coin Transcript} (reads : Hearing.Reads other hearing)
    {count : Nat} (bounded : hearing.blocksAtMost count) : other.blocksAtMost count :=
  (reads.blocks).1 count bounded

end Hearing.Reads

/-- The error carried along reads is at most any bound of the error of every block. -/
theorem readingError_le [DecidableEq CoinType] {Claim : Type}
    {other : Claim → Hearing Other CoinType Coin Transcript}
    {hearing : Claim → Hearing Message CoinType Coin Transcript}
    (reads : ∀ claim, Hearing.Reads (other claim) (hearing claim))
    {error : Claim → Path Message CoinType Coin → ENNReal} {largest : ENNReal}
    (below : ∀ claim path, error claim path ≤ largest) (claim : Claim)
    (path : Path Other CoinType Coin) : readingError reads error claim path ≤ largest := by
  unfold readingError
  split
  · exact below _ _
  · exact zero_le

/-- The round-by-round record of soundness carried along reads: where an interaction of other
values is an interaction of values read node by node, and accepts no more, a record of the
second gives one of the first, at the error after the values read. Its predicate is the
second's at the translated path, and false at a path that does not read. -/
@[expose] def RoundByRound.ofReads [DecidableEq CoinType]
    [∀ type, SampleableType (Coin type)] {Claim : Type}
    {first : Interaction Message CoinType Coin Claim Transcript Unit}
    {second : Interaction Other CoinType Coin Claim Transcript Unit}
    (reads : ∀ claim, Hearing.Reads (second.hearing claim) (first.hearing claim))
    (accepts : ∀ claim transcript output,
      second.accepts claim transcript output → first.accepts claim transcript output)
    {valid : Claim → Prop} {error : Claim → Path Message CoinType Coin → ENNReal}
    (sound : RoundByRound first (fun claim (_ : Unit) => valid claim) (fun _ (_ : Unit) => True)
      (Backward.unit Message CoinType Coin Claim) error) :
    RoundByRound second (fun claim (_ : Unit) => valid claim) (fun _ (_ : Unit) => True)
      (Backward.unit Other CoinType Coin Claim) (readingError reads error) where
  holds claim path candidate :=
    ∃ translated, (reads claim).translate path = some translated ∧
      sound.holds claim translated candidate
  start claim candidate held := by
    obtain ⟨translated, found, held⟩ := held
    rw [Hearing.Reads.translate_nil, Option.some.injEq] at found
    subst found
    exact sound.start claim candidate held
  heard claim path message candidate held := by
    obtain ⟨translated, found, held⟩ := held
    obtain ⟨before, read, prefixRead, rfl⟩ := (reads claim).translate_append_heard path found
    obtain ⟨⟨⟩, _, held⟩ := sound.heard claim before read candidate held
    exact ⟨(), rfl, before, prefixRead, held⟩
  finish claim path transcript output witness advanced accepted related := by
    rcases (reads claim).translate_of_advance path advanced with stuck | ⟨translated, after,
      rest, found, reached, _⟩
    · cases stuck
    · cases rest
      obtain ⟨⟨⟩, _, held⟩ := sound.finish claim translated transcript output witness reached
        (accepts _ _ _ accepted) related
      exact ⟨(), rfl, translated, found, held⟩
  bound claim path later advanced atCoin := by
    rcases (reads claim).translate_of_advance path advanced with rfl | ⟨translated, after,
      rest, found, reached, extend⟩
    · simp [Hearing.atCoin] at atCoin
    have known := sound.bound claim translated after reached (rest.atCoin_eq.symm.trans atCoin)
    have errorAt : readingError reads error claim path = error claim translated := by
      simp [readingError, found]
    rw [errorAt]
    refine le_of_eq_of_le ?_ known
    let fresh : Option (Path Message CoinType Coin) → Prop := fun coins =>
      ∃ drawn, coins = some drawn ∧ sound.holds claim (translated ++ drawn) () ∧
        ¬ sound.holds claim translated ()
    calc _ = Pr{let drawn ← later.block}[fresh (rest.translate drawn.1)] := by
          refine prEvent_congr _ _ _ fun drawn => ?_
          rw [extend]
          constructor
          · rintro ⟨⟨⟩, ⟨whole, read, held⟩, notBack⟩
            obtain ⟨coins, coinsRead, rfl⟩ := Option.map_eq_some_iff.mp read
            exact ⟨coins, coinsRead, held, fun before =>
              notBack ⟨(), Backward.unit_along _ _ _ _, translated, found, before⟩⟩
          · rintro ⟨coins, coinsRead, held, notBefore⟩
            refine ⟨(), ⟨translated ++ coins, by rw [coinsRead]; rfl, held⟩, ?_⟩
            rintro ⟨⟨⟩, -, same, sameFound, before⟩
            rw [found, Option.some.injEq] at sameFound
            subst sameFound
            exact notBefore before
      _ = Pr{let coins ← (fun drawn => rest.translate drawn.1) <$> later.block}[fresh coins] :=
          (prEvent_map _ _ _).symm
      _ = Pr{let coins ← (fun drawn => some drawn.1) <$> after.block}[fresh coins] := by
          rw [rest.translate_block]
      _ = Pr{let drawn ← after.block}[fresh (some drawn.1)] := prEvent_map _ _ _
      _ = _ := by
          refine prEvent_congr _ _ _ fun drawn => ?_
          constructor
          · rintro ⟨coins, coinsSome, held, notBefore⟩
            obtain rfl := Option.some.inj coinsSome
            exact ⟨(), held, fun ⟨⟨⟩, _, before⟩ => notBefore before⟩
          · rintro ⟨⟨⟩, held, notBack⟩
            exact ⟨drawn.1, rfl, held, fun before =>
              notBack ⟨(), Backward.unit_along _ _ _ _, before⟩⟩

end

end Demonstrandum
