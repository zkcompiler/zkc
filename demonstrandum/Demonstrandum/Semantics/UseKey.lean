module

public import Quod.Datum.Core
public import Quod.Datum.Key
import Quod.Datum.KeyBytes

/-!
# The key of a declaration of a use

A use declares its declarations under its own key (`Key.within`): the bytes of the use's key, a
slash and the bytes of the declaration's key. No operation of the interaction has a slash in its
key, so **a declaration of a use is no operation of the interaction**
(`Core.isInteraction_within`), at every use and every declaration.

SKELETON: real.
-/

namespace Quod.Datum

public section

/-- **A declaration of a use is no operation of the interaction.** -/
theorem Core.isInteraction_within (use key : Key) :
    Core.isInteraction (.declared (Key.within use key)) = false := by
  have send := Key.within_ne use key (other := key% "send") (by decide +kernel)
  have coin := Key.within_ne use key (other := key% "coin") (by decide +kernel)
  have receive := Key.within_ne use key (other := key% "receive") (by decide +kernel)
  have getCoin := Key.within_ne use key (other := key% "getCoin") (by decide +kernel)
  have sendTo := Key.within_ne use key (other := key% "sendTo") (by decide +kernel)
  have receiveFrom := Key.within_ne use key (other := key% "receiveFrom") (by decide +kernel)
  simp [Core.isInteraction, Core.publicPart, Core.sendTo, Core.receiveFrom, send, coin, receive,
    getCoin, sendTo, receiveFrom]

end

end Quod.Datum
