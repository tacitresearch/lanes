/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs
import Lanes.Lib.Encoding.CsvSound
import Lanes.Lib.Encoding.DerSound
import Lanes.Lib.Encoding.Base32
import Lanes.Lib.Crypto.Aead
import Lanes.Lib.Crypto.Hkdf

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Lib/`. -/

-- Lanes.Lib.Encoding.DerSound
lanes_gate [
  Lanes.Der.read?_eq_some_iff,
  Lanes.Der.read?_encode,
  Lanes.Der.int?_eq_some_iff,
  Lanes.Der.bits?_eq_some_iff,
  Lanes.Der.oid?_oid,
  Lanes.Der.oid_of_oid?,
  Lanes.Der.utcTime?_utcTime,
  Lanes.Der.utcTime_of_utcTime?,
  Lanes.Der.generalizedTime?_generalizedTime,
  Lanes.Der.generalizedTime_of_generalizedTime?,
  Lanes.Der.octets?_eq_some_iff,
  Lanes.Der.sequence?_eq_some_iff,
  Lanes.Der.bool?_eq_some_iff
]

-- Lanes.Lib.Crypto.Aead
lanes_gate [
  Lanes.Aead.decrypt_encrypt,
  Lanes.Aead.size_encrypt
]

-- Lanes.Lib.Crypto.Hkdf
lanes_gate [Lanes.Hkdf.size_expand]

-- Lanes.Lib.Crypto.Hmac
lanes_gate [Lanes.Bytes.unhex?_hex]

-- Lanes.Lib.Crypto.Native
lanes_gate [Lanes.Bytes.same_iff]

-- Lanes.Lib.Crypto.PublicKey
lanes_gate [
  Lanes.Bytes.size_ofNat,
  Lanes.Rsa.powMod_eq
]

-- Lanes.Lib.Encoding.Base32
lanes_gate [
  Lanes.Base32.decode_eq_some_iff,
  Lanes.Base32.decode_encode,
  Lanes.Base32.length_encode,
  Lanes.Base32.encodeList_eq_encodeListTR,
  Lanes.Base32.decodeList_eq_decodeListTR
]

-- Lanes.Lib.Encoding.Base64
lanes_gate [
  Lanes.Base64.decode_eq_some_iff,
  Lanes.Base64.decode_encode,
  Lanes.Base64.allowed_of_mem_encode,
  Lanes.Base64.length_encode,
  Lanes.Base64.encodeList_eq_encodeListTR,
  Lanes.Base64.decodeList_eq_decodeListTR,
  Lanes.Base64.decode_eq_none_of_not_allowed,
  Lanes.Base64.decode_eq_none_of_length
]

-- Lanes.Lib.Encoding.CsvSound
lanes_gate [Lanes.Csv.parse_write]

-- Lanes.Lib.Encoding.Digits
lanes_gate [
  Lanes.Digits.ofChars?_toChars,
  Lanes.Digits.ofChars?_fixed,
  Lanes.Digits.head_toChars,
  Lanes.Digits.join_split
]

-- Lanes.Lib.Encoding.Json.BasicSound
lanes_gate [
  Lanes.Json.isNull_iff,
  Lanes.Json.getBool?_eq_ok,
  Lanes.Json.getStr?_eq_ok,
  Lanes.Json.getNum?_eq_ok,
  Lanes.Json.getArr?_eq_ok,
  Lanes.Json.getObj?_eq_ok,
  Lanes.Json.getInt?_eq_ok,
  Lanes.Json.getNat?_eq_ok,
  Lanes.Json.getArrVal?_eq_ok,
  Lanes.Json.getObjVal?_eq_ok,
  Lanes.Json.getObjVal?_mkObj
]

-- Lanes.Lib.Encoding.Json.Classes
lanes_gate [
  Lanes.fromJson?_toJson_json,
  Lanes.fromJson?_toJson_jsonNumber,
  Lanes.fromJson?_toJson_unit,
  Lanes.fromJson?_toJson_bool,
  Lanes.fromJson?_toJson_nat,
  Lanes.fromJson?_toJson_int,
  Lanes.fromJson?_toJson_string,
  Lanes.fromJson?_toJson_fin,
  Lanes.fromJson?_toJson_array,
  Lanes.fromJson?_toJson_list,
  Lanes.fromJson?_toJson_prod,
  Lanes.fromJson?_toJson_none,
  Lanes.fromJson?_toJson_some,
  Lanes.fromJson?_toJson_int64,
  Lanes.fromJson?_toJson_subtype,
  Lanes.fromJson?_toJson_option
]

-- Lanes.Lib.Encoding.Json.Derive
lanes_gate [
  Lanes.Json.Fields.readObject_object,
  Lanes.Json.Codec.object,
  Lanes.Json.Codec.ofAlts,
  Lanes.Json.plain_mkObj,
  Lanes.Json.plain_tag
]

-- Lanes.Lib.Encoding.Json.ParserSound
lanes_gate [
  Lanes.Json.Parser.rest_next,
  Lanes.Json.Parser.rest_eq_nil,
  Lanes.Json.parse_complete,
  Lanes.Json.parse_sound,
  Lanes.Json.parse_iff,
  Lanes.Json.parse_compress,
  Lanes.Json.parse_pretty
]

-- Lanes.Lib.Encoding.Json.PrinterSound
lanes_gate [
  Lanes.Json.text_compress,
  Lanes.Json.text_pretty,
  Lanes.Json.fromUTF8?_compress,
  Lanes.Json.fromUTF8?_pretty,
  Lanes.Json.number_toString,
  Lanes.Json.ofScientific_mantissa,
  Lanes.Json.compress_printable,
  Lanes.Json.utf8ByteSize_toString_int64,
  Lanes.Json.utf8ByteSize_compress_mkObj_filter
]

-- Lanes.Lib.LogSound
lanes_gate [
  Lanes.Log.render_printable,
  Lanes.Log.render_oneLine,
  Lanes.Log.parse_render
]

-- Lanes.Lib.Metrics
lanes_gate [
  Lanes.Metrics.Histogram.observeAll_eq,
  Lanes.Metrics.Histogram.buckets_pairwise,
  Lanes.Metrics.Histogram.buckets_getLast,
  Lanes.Metrics.readLabelValue_escapeLabel,
  Lanes.Metrics.readHelp_escapeHelp,
  Lanes.Metrics.newline_not_mem_escapeLabel,
  Lanes.Metrics.newline_not_mem_escapeHelp,
  Lanes.Metrics.valid_sanitize,
  Lanes.Metrics.sanitize_of_valid
]

-- Lanes.Lib.Net.Deadline
lanes_gate [
  Lanes.Deadline.Watch.start_due,
  Lanes.Deadline.Watch.start_watcher,
  Lanes.Deadline.Watch.start_late,
  Lanes.Deadline.Watch.start_watched,
  Lanes.Deadline.Watch.finish_watched,
  Lanes.Deadline.Watch.wake_watched,
  Lanes.Deadline.Watch.wake_sleep,
  Lanes.Deadline.Watch.wake_close,
  Lanes.Deadline.Watch.wake_leave
]

-- Lanes.Lib.Net.Ip
lanes_gate [
  Lanes.Ip.parse_print,
  Lanes.Ip.longestZeroRun_some,
  Lanes.Ip.longestZeroRun_none,
  Lanes.Ip.Prefix.parse_print,
  Lanes.Ip.Prefix.contains_iff,
  Lanes.Ip.isLoopback_v4,
  Lanes.Ip.isLoopback_v6,
  Lanes.Ip.clientKey_mapped,
  Lanes.Ip.clientKey_same_net,
  Lanes.Ip.clientKey_other_net,
  Lanes.Ip.clientKey_clientKey,
  Lanes.Net.Address.preferred_spec,
  Lanes.Net.Address.preferred_isSome,
  Lanes.Ip.Prefix.masked_masked,
  Lanes.Ip.Prefix.contains_masked
]

-- Lanes.Lib.Net.Percent
lanes_gate [
  Lanes.Http.percentDecode_percentEncode,
  Lanes.Http.percentEncode_plain
]

-- Lanes.Lib.Net.ChannelSound
lanes_gate [
  Lanes.Channel.Reading.sound_run,
  Lanes.Channel.Ending.sound_run,
  Lanes.Channel.settle_ready,
  Lanes.Channel.settle_farewell,
  Lanes.Channel.settle_clear,
  Lanes.Channel.drained_iff,
  Lanes.Channel.next_give,
  Lanes.Channel.next_failed,
  Lanes.Channel.next_socket,
  Lanes.Channel.of_empty,
  Lanes.Channel.classify_ended,
  Lanes.Channel.classify_retry_iff
]

-- Lanes.Lib.Net.DialSound
lanes_gate [
  Lanes.Dial.resolved_found,
  Lanes.Dial.resolved_none,
  Lanes.Dial.Lookups.latest_run,
  Lanes.Dial.route_shaking,
  Lanes.Dial.shaken_up,
  Lanes.Dial.Dialing.sound_run
]

-- Lanes.Lib.Net.UrlSound
lanes_gate [
  Lanes.Url.parse_print,
  Lanes.Url.parse_print_of_valid,
  Lanes.Url.dotFree_removeDots,
  Lanes.Url.removeDots_of_dotFree,
  Lanes.Url.removeDots_removeDots,
  Lanes.Url.resolve_of_scheme,
  Lanes.Url.resolve_of_absolute,
  Lanes.Url.dotFree_resolve,
  Lanes.Url.normalize_normalize
]

-- Lanes.Lib.Pool
lanes_gate [
  Lanes.Pool.run_out,
  Lanes.Pool.run_size,
  Lanes.Pool.run_waiting,
  Lanes.Pool.never_again,
  Lanes.Pool.close_closed,
  Lanes.Pool.closed_quiet
]

-- Lanes.Lib.RateLimit
lanes_gate [
  Lanes.RateLimit.credit_allow_le,
  Lanes.RateLimit.credit_reserve_le,
  Lanes.RateLimit.credit_allowAll_le,
  Lanes.RateLimit.allowed_le,
  Lanes.RateLimit.allow_after_reserve
]

-- Lanes.Lib.RateLimit.Table
lanes_gate [
  Lanes.RateLimit.Table.size_allow_le,
  Lanes.RateLimit.Table.allowed_le,
  Lanes.RateLimit.shardConfig_bucket,
  Lanes.RateLimit.shardConfig_keys_max_le,
  Lanes.RateLimit.shardConfig_keys_max_zero,
  Lanes.RateLimit.shardConfig_keys_max_pos,
  Lanes.RateLimit.Table.shard_size_allow_le,
  Lanes.RateLimit.Table.shard_allowed_le
]

-- Lanes.Lib.Time.Civil
lanes_gate [
  Lanes.Civil.ofDays_toDays,
  Lanes.Civil.toDays_ofDays,
  Lanes.Civil.ofUnix_toUnix,
  Lanes.Civil.toUnix_ofUnix
]

-- Lanes.Lib.Time.Format
lanes_gate [
  Lanes.TimeFormat.parseRfc3339_print,
  Lanes.TimeFormat.parseHttpDate_print
]

-- Lanes.Lib.Net.Ip
lanes_gate [
  Lanes.Ip.Addr.ofBytes?_toBytes,
  Lanes.Ip.Addr.toBytes_ofBytes?,
  Lanes.Ip.Addr.ofStd_toStd,
  Lanes.Ip.Addr.toStd_ofStd
]

-- Lanes.Lib.TimerQueue
lanes_gate [
  Lanes.TimerQueue.WellFormed.empty,
  Lanes.TimerQueue.WellFormed.push,
  Lanes.TimerQueue.perm_push,
  Lanes.TimerQueue.WellFormed.pop?,
  Lanes.TimerQueue.perm_pop?,
  Lanes.TimerQueue.pop?_min,
  Lanes.TimerQueue.popDue_spec,
  Lanes.TimerQueue.WellFormed.filter,
  Lanes.TimerQueue.perm_filter,
  Lanes.TimerQueue.WellFormed.prune,
  Lanes.TimerQueue.prune_eq_or_perm,
  Lanes.TimerQueue.perm_prune_filter,
  Lanes.TimerQueue.mem_prune,
  Lanes.TimerQueue.size_prune_le
]


