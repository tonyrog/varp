# synth: a generator of synthetic transition systems for bmc (bmcgen.erl)
# varp is built in ..
ERLC_FLAGS = +debug_info

all: bmcgen.beam

%.beam: %.erl
	erlc $(ERLC_FLAGS) -o . $<

# the default suite into ./suite, then run it
suite: all
	erl -noshell -pa . -pa ../ebin -eval 'bmcgen:main(["suite", "suite"]), halt().'

run: all
	erl -noshell -pa . -pa ../ebin -eval 'bmcgen:main(["run", "suite"]), halt().'

clean:
	rm -f *.beam
