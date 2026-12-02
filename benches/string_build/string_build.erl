%% String building: makes texts and binaries of 100 to 200 KB by putting parts on
%% the end, a byte, a word, a number and a thousand bytes at a time. Erlang appends
%% to a binary. Written for this suite.
-module(string_build).
-export([main/0]).

-define(ROUNDS, 20).
-define(LETTERS, 100000).
-define(WORDS, 20000).
-define(NUMBERS, 20000).
-define(BLOCKS, 200).
-define(BLOCK_SIZE, 1000).
-define(BYTES, 100000).
-define(FRAMES, 10000).

alphabet() ->
    {<<"a">>, <<"e">>, <<"i">>, <<"l">>, <<"n">>, <<"o">>, <<"r">>, <<"s">>, <<"t">>, <<"\n">>}.

vocabulary() ->
    {<<"amber">>, <<"birch">>, <<"cedar">>, <<"delta">>, <<"ember">>, <<"flint">>,
     <<"grove">>, <<"heath">>}.

next(Seed) -> (Seed * 1309 + 13849) rem 65536.

mix(H, V) -> (H * 31 + V) rem 1000000007.

spell(0, _Seed, Acc) -> Acc;
spell(N, Seed, Acc) ->
    Letter = element(Seed rem 10 + 1, alphabet()),
    spell(N - 1, next(Seed), <<Acc/binary, Letter/binary>>).

list(0, _Seed, Acc) -> Acc;
list(N, Seed, Acc) ->
    Word = element(Seed rem 8 + 1, vocabulary()),
    list(N - 1, next(Seed), <<Acc/binary, ",", Word/binary>>).

count(0, _Seed, Acc) -> Acc;
count(N, Seed, Acc) ->
    count(N - 1, next(Seed), <<Acc/binary, (integer_to_binary(Seed))/binary, ";">>).

paste(0, _Block, Acc) -> Acc;
paste(N, Block, Acc) -> paste(N - 1, Block, <<Acc/binary, Block/binary>>).

encode(0, _Seed, Acc) -> Acc;
encode(N, Seed, Acc) -> encode(N - 1, next(Seed), <<Acc/binary, Seed:8>>).

frame(0, _Payload, Acc) -> Acc;
frame(N, Payload, Acc) -> frame(N - 1, Payload, <<Acc/binary, N:16, Payload/binary>>).

%% Reads every 97th byte and the length.
check(B, I, H) when I >= byte_size(B) -> mix(H, byte_size(B));
check(B, I, H) -> check(B, I + 97, mix(H, binary:at(B, I))).

run(0, _Seed, H) -> H;
run(N, Seed, H) ->
    Block = spell(?BLOCK_SIZE, Seed, <<>>),
    Payload = element(Seed rem 8 + 1, vocabulary()),
    H1 = check(spell(?LETTERS, Seed, <<>>), 0, H),
    H2 = check(list(?WORDS, Seed, <<>>), 0, H1),
    H3 = check(count(?NUMBERS, Seed, <<>>), 0, H2),
    H4 = check(paste(?BLOCKS, Block, <<>>), 0, H3),
    H5 = check(encode(?BYTES, Seed, <<>>), 0, H4),
    H6 = check(frame(?FRAMES, Payload, <<>>), 0, H5),
    run(N - 1, next(Seed), H6).

main() -> io:format("~p~n", [run(?ROUNDS, 42, 7)]).
